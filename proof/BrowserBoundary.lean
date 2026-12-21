import Lean
import BrowserPlatform
import TodoSnapshot
import BrowserJson

namespace BrowserBoundary

inductive Shape where
  | unit | u32 | i32 | f64 | bool | text | optionalText | snapshot | optionalSnapshot
  /-- A member that reports a DOMException as `Err(DomError)`. -/
  | result (ok : Shape)
  /-- A Rust `fn(&mut State, Event)` that the host calls for each event. The
      model treats the function as opaque. -/
  | eventCallback
  /-- A Rust `fn(&mut State)` that the host calls when a timer fires. -/
  | timerCallback
  /-- A Rust `fn(&mut State, Result<String, DomError>)` that the host calls
      when a fetch settles. -/
  | fetchCallback
  /-- A `Function` handle `{ raw }` naming a registered callback. -/
  | functionHandle

/-- The DOMException name a throwing member reports to Rust. -/
structure DomError where
  name : String

def decodeDomError : Wire → Option DomError
  | .object [(key, .text name)] => if key = "name" then some ⟨name⟩ else none
  | _ => none

def Shape.RustValue : Shape → Type
  | .unit => Unit
  | .u32 => U32
  | .i32 => I32
  | .f64 => Float
  | .bool => Bool
  | .text => String
  | .optionalText => Option String
  | .snapshot => Snapshot
  | .optionalSnapshot => Option Snapshot
  | .result ok => Except DomError ok.RustValue
  | .eventCallback => Unit
  | .timerCallback => Unit
  | .fetchCallback => Unit
  | .functionHandle => U32

/-- Decode a value that is not itself a `result`. -/
def decodeBase : (shape : Shape) → Wire → Option shape.RustValue
  | .unit, .unit => some ()
  | .unit, _ => none
  | .u32, value => decodeU32 value
  | .i32, value => decodeI32 value
  | .f64, value => decodeF64 value
  | .bool, value => decodeBool value
  | .text, value => decodeText value
  | .optionalText, .null => some none
  | .optionalText, .object [(key, value)] =>
    if key = "value" then (decodeText value).map some else none
  | .optionalText, _ => none
  | .snapshot, value => decodeSnapshot value
  | .optionalSnapshot, .object fields => some (fields.lookup "value" >>= decodeSnapshot)
  | .optionalSnapshot, _ => some none
  | .eventCallback, .callable => some ()
  | .eventCallback, _ => none
  | .timerCallback, .callable => some ()
  | .timerCallback, _ => none
  | .fetchCallback, .callable => some ()
  | .fetchCallback, _ => none
  | .functionHandle, .object [(key, value)] => if key = "raw" then decodeU32 value else none
  | .functionHandle, _ => none
  | .result _, _ => none

/-- A result is exactly one `ok` or `err` field. Results do not nest. -/
def decode : (shape : Shape) → Wire → Option shape.RustValue
  | .result ok, .object [(key, value)] =>
    if key = "ok" then (decodeBase ok value).map Except.ok
    else if key = "err" then (decodeDomError value).map Except.error
    else none
  | .result _, _ => none
  | shape, value => decodeBase shape value

def validArgs : List Shape → List Wire → Bool
  | [], [] => true
  | s :: ss, v :: vs => (decode s v).isSome && validArgs ss vs
  | _, _ => false

structure Call where
  name : String
  args : List Shape
  result : Shape
  operation : BrowserPlatform.Operation

def Call.native (call : Call) : String :=
  BrowserPlatform.render call.name call.operation

def checkResult (call : Call) (args : List Wire) (value : Wire) :
    Option call.result.RustValue :=
  if validArgs call.args args then decode call.result value else none

theorem call_rejects_bad_args (call : Call) (args : List Wire) (value : Wire)
    (bad : validArgs call.args args = false) :
    checkResult call args value = none := by
  simp [checkResult, bad]

theorem checked_u32_preserves_exact_value (raw : Wire) (n : U32)
    (h : decodeU32 raw = some n) :
    raw = .nat n.val ∨ (raw = .negZero ∧ n = 0) := by
  cases raw <;> simp only [decodeU32] at h
  all_goals try contradiction
  · rename_i value
    split at h
    · injection h with eq
      exact .inl (congrArg Wire.nat (congrArg Fin.val eq))
    · contradiction
  · injection h with eq
    exact .inr ⟨rfl, eq.symm⟩

/-- An admitted `i32` is the exact integer the host sent, never a rounded or
    wrapped one. -/
theorem checked_i32_preserves_exact_value (raw : Wire) (n : I32)
    (h : decodeI32 raw = some n) :
    (∃ value, raw = .nat value ∧ n.val = value) ∨
      (∃ value, raw = .negative value ∧ n.val = -(value : Int)) := by
  cases raw with
  | nat value =>
    dsimp only [decodeI32] at h
    split at h
    · cases h
      exact .inl ⟨value, rfl, rfl⟩
    · contradiction
  | negative value =>
    dsimp only [decodeI32] at h
    split at h
    · cases h
      exact .inr ⟨value, rfl, rfl⟩
    · contradiction
  | _ => cases h

theorem malformed_snapshot_recovers (fields : List (String × Wire))
    (h : (fields.lookup "value" >>= decodeSnapshot) = none) :
    decode .optionalSnapshot (.object fields) = some none := by
  change some (fields.lookup "value" >>= decodeSnapshot) = some none
  rw [h]

theorem admitted_call (call : Call) (args : List Wire) (value : Wire)
    (result : call.result.RustValue) (h : checkResult call args value = some result) :
    validArgs call.args args = true ∧ decode call.result value = some result := by
  unfold checkResult at h
  split at h
  · simp_all
  · contradiction

def calls : List Call := [
  ⟨"dom_query", [.u32, .text], .result .u32, .generated⟩,
  ⟨"dom_query_all", [.u32, .text], .result .u32, .generated⟩,
  ⟨"dom_node_list_length", [.u32], .u32, .generated⟩,
  ⟨"dom_node_list_item", [.u32, .u32], .u32, .generated⟩,
  ⟨"dom_elements_by_class_name", [.u32, .text], .u32, .generated⟩,
  ⟨"dom_children", [.u32], .u32, .generated⟩,
  ⟨"dom_collection_length", [.u32], .u32, .generated⟩,
  ⟨"dom_collection_item", [.u32, .u32], .u32, .generated⟩,
  ⟨"dom_create", [.text], .result .u32, .generated⟩,
  ⟨"dom_get_element_by_id", [.text], .u32, .generated⟩,
  ⟨"dom_closest", [.u32, .text], .result .u32, .generated⟩,
  ⟨"dom_html", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_text", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_text_content", [.u32], .optionalText, .generated⟩,
  ⟨"dom_number_text", [.u32, .u32], .unit, .generated⟩,
  ⟨"dom_append", [.u32, .u32], .result .unit, .generated⟩,
  ⟨"dom_prepend", [.u32, .u32], .result .unit, .generated⟩,
  ⟨"dom_before", [.u32, .u32], .result .unit, .generated⟩,
  ⟨"dom_after", [.u32, .u32], .result .unit, .generated⟩,
  ⟨"dom_replace_with", [.u32, .u32], .result .unit, .generated⟩,
  ⟨"dom_insert_before", [.u32, .u32, .u32], .result .unit, .generated⟩,
  ⟨"dom_first_child", [.u32], .u32, .generated⟩,
  ⟨"dom_next_sibling", [.u32], .u32, .generated⟩,
  ⟨"dom_last_child", [.u32], .u32, .generated⟩,
  ⟨"dom_previous_sibling", [.u32], .u32, .generated⟩,
  ⟨"dom_parent", [.u32], .u32, .generated⟩,
  ⟨"dom_child_element_count", [.u32], .u32, .generated⟩,
  ⟨"dom_has_child_nodes", [.u32], .bool, .generated⟩,
  ⟨"dom_is_connected", [.u32], .bool, .generated⟩,
  ⟨"dom_remove_child", [.u32, .u32], .result .unit, .generated⟩,
  ⟨"dom_replace_children", [.u32, .u32], .unit, .generated⟩,
  ⟨"dom_clear_children", [.u32], .unit, .generated⟩,
  ⟨"dom_remove", [.u32], .unit, .generated⟩,
  ⟨"dom_attribute", [.u32, .text, .text], .result .unit, .generated⟩,
  ⟨"dom_id", [.u32, .u32], .unit, .generated⟩,
  ⟨"dom_get_id", [.u32], .u32, .generated⟩,
  ⟨"dom_get_attribute", [.u32, .text], .optionalText, .generated⟩,
  ⟨"dom_has_attribute", [.u32, .text], .bool, .generated⟩,
  ⟨"dom_remove_attribute", [.u32, .text], .result .unit, .generated⟩,
  ⟨"dom_toggle_attribute", [.u32, .text], .result .bool, .generated⟩,
  ⟨"dom_toggle_attribute_with_force", [.u32, .text, .bool], .result .bool, .generated⟩,
  ⟨"dom_class_list", [.u32], .u32, .generated⟩,
  ⟨"dom_token_list_add", [.u32, .text], .result .unit, .generated⟩,
  ⟨"dom_token_list_remove", [.u32, .text], .result .unit, .generated⟩,
  ⟨"dom_token_list_toggle", [.u32, .text], .result .bool, .generated⟩,
  ⟨"dom_token_list_toggle_with_force", [.u32, .text, .bool], .result .bool, .generated⟩,
  ⟨"dom_token_list_contains", [.u32, .text], .bool, .generated⟩,
  ⟨"dom_token_list_length", [.u32], .u32, .generated⟩,
  ⟨"dom_token_list_item", [.u32, .u32], .optionalText, .generated⟩,
  ⟨"dom_tag_name", [.u32], .text, .generated⟩,
  ⟨"dom_element_id", [.u32], .text, .generated⟩,
  ⟨"dom_set_element_id", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_class_name", [.u32], .text, .generated⟩,
  ⟨"dom_set_class_name", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_scroll_top", [.u32], .i32, .generated⟩,
  ⟨"dom_set_scroll_top", [.u32, .i32], .unit, .generated⟩,
  ⟨"dom_scroll_left", [.u32], .i32, .generated⟩,
  ⟨"dom_set_scroll_left", [.u32, .i32], .unit, .generated⟩,
  ⟨"dom_scroll_width", [.u32], .i32, .generated⟩,
  ⟨"dom_scroll_height", [.u32], .i32, .generated⟩,
  ⟨"dom_client_top", [.u32], .i32, .generated⟩,
  ⟨"dom_client_left", [.u32], .i32, .generated⟩,
  ⟨"dom_client_width", [.u32], .i32, .generated⟩,
  ⟨"dom_client_height", [.u32], .i32, .generated⟩,
  ⟨"dom_offset_parent", [.u32], .u32, .generated⟩,
  ⟨"dom_offset_top", [.u32], .i32, .generated⟩,
  ⟨"dom_offset_left", [.u32], .i32, .generated⟩,
  ⟨"dom_offset_width", [.u32], .i32, .generated⟩,
  ⟨"dom_offset_height", [.u32], .i32, .generated⟩,
  ⟨"dom_get_bounding_client_rect", [.u32], .u32, .generated⟩,
  ⟨"dom_rect_x", [.u32], .f64, .generated⟩,
  ⟨"dom_rect_set_x", [.u32, .f64], .unit, .generated⟩,
  ⟨"dom_rect_y", [.u32], .f64, .generated⟩,
  ⟨"dom_rect_set_y", [.u32, .f64], .unit, .generated⟩,
  ⟨"dom_rect_width", [.u32], .f64, .generated⟩,
  ⟨"dom_rect_set_width", [.u32, .f64], .unit, .generated⟩,
  ⟨"dom_rect_height", [.u32], .f64, .generated⟩,
  ⟨"dom_rect_set_height", [.u32, .f64], .unit, .generated⟩,
  ⟨"dom_rect_top", [.u32], .f64, .generated⟩,
  ⟨"dom_rect_right", [.u32], .f64, .generated⟩,
  ⟨"dom_rect_bottom", [.u32], .f64, .generated⟩,
  ⟨"dom_rect_left", [.u32], .f64, .generated⟩,
  ⟨"dom_matches", [.u32, .text], .result .bool, .generated⟩,
  ⟨"dom_contains", [.u32, .u32], .bool, .generated⟩,
  ⟨"dom_get_hidden", [.u32], .bool, .generated⟩,
  ⟨"dom_hidden", [.u32, .bool], .unit, .generated⟩,
  ⟨"dom_checked", [.u32], .bool, .generated⟩,
  ⟨"dom_set_checked", [.u32, .bool], .unit, .generated⟩,
  ⟨"dom_value", [.u32], .text, .generated⟩,
  ⟨"dom_set_value", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_disabled", [.u32], .bool, .generated⟩,
  ⟨"dom_set_disabled", [.u32, .bool], .unit, .generated⟩,
  ⟨"dom_placeholder", [.u32], .text, .generated⟩,
  ⟨"dom_set_placeholder", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_select", [.u32], .unit, .generated⟩,
  ⟨"dom_focus", [.u32], .result .unit, .generated⟩,
  ⟨"dom_blur", [.u32], .result .unit, .generated⟩,
  ⟨"dom_key", [.u32], .text, .generated⟩,
  ⟨"dom_code", [.u32], .text, .generated⟩,
  ⟨"dom_repeat", [.u32], .bool, .generated⟩,
  ⟨"dom_is_composing", [.u32], .bool, .generated⟩,
  ⟨"dom_ctrl_key", [.u32], .bool, .generated⟩,
  ⟨"dom_shift_key", [.u32], .bool, .generated⟩,
  ⟨"dom_alt_key", [.u32], .bool, .generated⟩,
  ⟨"dom_meta_key", [.u32], .bool, .generated⟩,
  ⟨"dom_prevent_default", [.u32], .unit, .generated⟩,
  ⟨"dom_stop_propagation", [.u32], .unit, .generated⟩,
  ⟨"dom_stop_immediate_propagation", [.u32], .unit, .generated⟩,
  ⟨"dom_bubbles", [.u32], .bool, .generated⟩,
  ⟨"dom_cancelable", [.u32], .bool, .generated⟩,
  ⟨"dom_default_prevented", [.u32], .bool, .generated⟩,
  ⟨"dom_event_type", [.u32], .text, .generated⟩,
  ⟨"dom_target", [.u32], .u32, .generated⟩,
  ⟨"dom_current_target", [.u32], .u32, .generated⟩,
  ⟨"dom_hash", [], .result .text, .generated⟩,
  ⟨"dom_performance", [], .u32, .generated⟩,
  ⟨"dom_performance_now", [.u32], .f64, .generated⟩,
  ⟨"dom_console_log", [.text], .unit, .generated⟩,
  ⟨"dom_console_info", [.text], .unit, .generated⟩,
  ⟨"dom_console_warn", [.text], .unit, .generated⟩,
  ⟨"dom_console_error", [.text], .unit, .generated⟩,
  ⟨"dom_console_debug", [.text], .unit, .generated⟩,
  ⟨"dom_location", [], .u32, .generated⟩,
  ⟨"dom_location_href", [.u32], .result .text, .generated⟩,
  ⟨"dom_location_pathname", [.u32], .result .text, .generated⟩,
  ⟨"dom_location_search", [.u32], .result .text, .generated⟩,
  ⟨"dom_location_hash", [.u32], .result .text, .generated⟩,
  ⟨"dom_location_set_hash", [.u32, .text], .result .unit, .generated⟩,
  ⟨"dom_dataset", [.u32], .u32, .generated⟩,
  ⟨"dom_dataset_get", [.u32, .text], .optionalText, .generated⟩,
  ⟨"dom_dataset_set", [.u32, .text, .text], .result .unit, .generated⟩,
  ⟨"dom_dataset_delete", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_style", [.u32], .u32, .generated⟩,
  ⟨"dom_style_get_property_value", [.u32, .text], .result .text, .generated⟩,
  ⟨"dom_style_set_property", [.u32, .text, .text], .result .unit, .generated⟩,
  ⟨"dom_style_remove_property", [.u32, .text], .result .text, .generated⟩,
  ⟨"dom_canvas_get_context", [.u32, .text], .result .u32, .generated⟩,
  ⟨"dom_canvas_height", [.u32], .u32, .generated⟩,
  ⟨"dom_canvas_set_height", [.u32, .u32], .unit, .generated⟩,
  ⟨"dom_canvas_set_width", [.u32, .u32], .unit, .generated⟩,
  ⟨"dom_canvas_width", [.u32], .u32, .generated⟩,
  ⟨"dom_context_arc", [.u32, .f64, .f64, .f64, .f64, .f64], .result .unit, .generated⟩,
  ⟨"dom_context_begin_path", [.u32], .unit, .generated⟩,
  ⟨"dom_context_clear_rect", [.u32, .f64, .f64, .f64, .f64], .unit, .generated⟩,
  ⟨"dom_context_close_path", [.u32], .unit, .generated⟩,
  ⟨"dom_context_fill", [.u32], .unit, .generated⟩,
  ⟨"dom_context_fill_rect", [.u32, .f64, .f64, .f64, .f64], .unit, .generated⟩,
  ⟨"dom_context_fill_text", [.u32, .text, .f64, .f64], .result .unit, .generated⟩,
  ⟨"dom_context_font", [.u32], .text, .generated⟩,
  ⟨"dom_context_global_alpha", [.u32], .f64, .generated⟩,
  ⟨"dom_context_line_to", [.u32, .f64, .f64], .unit, .generated⟩,
  ⟨"dom_context_line_width", [.u32], .f64, .generated⟩,
  ⟨"dom_context_move_to", [.u32, .f64, .f64], .unit, .generated⟩,
  ⟨"dom_context_rect", [.u32, .f64, .f64, .f64, .f64], .unit, .generated⟩,
  ⟨"dom_context_restore", [.u32], .unit, .generated⟩,
  ⟨"dom_context_rotate", [.u32, .f64], .result .unit, .generated⟩,
  ⟨"dom_context_save", [.u32], .unit, .generated⟩,
  ⟨"dom_context_scale", [.u32, .f64, .f64], .result .unit, .generated⟩,
  ⟨"dom_context_set_fill_style_str", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_context_set_font", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_context_set_global_alpha", [.u32, .f64], .unit, .generated⟩,
  ⟨"dom_context_set_line_width", [.u32, .f64], .unit, .generated⟩,
  ⟨"dom_context_set_stroke_style_str", [.u32, .text], .unit, .generated⟩,
  ⟨"dom_context_stroke", [.u32], .unit, .generated⟩,
  ⟨"dom_context_stroke_rect", [.u32, .f64, .f64, .f64, .f64], .unit, .generated⟩,
  ⟨"dom_context_translate", [.u32, .f64, .f64], .result .unit, .generated⟩,
  ⟨"dom_local_storage", [], .result .u32, .generated⟩,
  ⟨"dom_storage_get_item", [.u32, .text], .result .optionalText, .generated⟩,
  ⟨"dom_storage_set_item", [.u32, .text, .text], .result .unit, .generated⟩,
  ⟨"dom_storage_remove_item", [.u32, .text], .result .unit, .generated⟩,
  ⟨"dom_keyboard_event", [.u32], .u32, .generated⟩,
  ⟨"dom_input_event", [.u32], .u32, .generated⟩,
  ⟨"dom_focus_event", [.u32], .u32, .generated⟩,
  ⟨"dom_submit_event", [.u32], .u32, .generated⟩,
  ⟨"dom_input_data", [.u32], .optionalText, .generated⟩,
  ⟨"dom_input_input_type", [.u32], .text, .generated⟩,
  ⟨"dom_input_is_composing", [.u32], .bool, .generated⟩,
  ⟨"dom_focus_related_target", [.u32], .u32, .generated⟩,
  ⟨"dom_submit_submitter", [.u32], .u32, .generated⟩,
  ⟨"dom_mouse_event", [.u32], .u32, .generated⟩,
  ⟨"dom_mouse_screen_x", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_screen_y", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_client_x", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_client_y", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_x", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_y", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_page_x", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_page_y", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_offset_x", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_offset_y", [.u32], .i32, .generated⟩,
  ⟨"dom_mouse_ctrl_key", [.u32], .bool, .generated⟩,
  ⟨"dom_mouse_shift_key", [.u32], .bool, .generated⟩,
  ⟨"dom_mouse_alt_key", [.u32], .bool, .generated⟩,
  ⟨"dom_mouse_meta_key", [.u32], .bool, .generated⟩,
  ⟨"dom_text_eq", [.text, .text], .bool, .generated⟩,
  ⟨"dom_add_event_listener", [.u32, .text, .u32], .result .unit, .generated⟩,
  ⟨"dom_remove_event_listener", [.u32, .text, .u32], .result .unit, .generated⟩,
  ⟨"dom_add_event_listener_with_options", [.u32, .text, .u32, .u32, .u32, .u32], .result .unit,
    .generated⟩,
  ⟨"dom_remove_event_listener_with_options", [.u32, .text, .u32, .u32], .result .unit,
    .generated⟩,
  ⟨"dom_scroll_into_view", [.u32], .unit, .generated⟩,
  ⟨"dom_scroll_into_view_with_bool", [.u32, .bool], .unit, .generated⟩,
  ⟨"dom_scroll_into_view_with_options", [.u32, .u32, .u32, .u32, .u32], .unit, .generated⟩,
  ⟨"dom_set_timeout", [.u32, .i32], .result .i32, .generated⟩,
  ⟨"dom_clear_timeout", [.i32], .unit, .generated⟩,
  ⟨"dom_request_animation_frame", [.u32], .result .i32, .generated⟩,
  ⟨"dom_cancel_animation_frame", [.i32], .result .unit, .generated⟩,
  ⟨"dom_fetch_text", [.text, .u32], .unit, .generated⟩,
  ⟨"dom_event_function", [.eventCallback], .functionHandle,
    .statements ["handler"] "  return eventFunction(handler);"⟩,
  ⟨"dom_timer_function", [.timerCallback], .functionHandle,
    .statements ["handler"] "  return timerFunction(handler);"⟩,
  ⟨"dom_fetch_function", [.fetchCallback], .functionHandle,
    .statements ["handler"] "  return fetchFunction(handler);"⟩,
  ⟨"dom_read_json", [.text], .optionalSnapshot,
    .statements ["key"] r#"  try {
    const json = localStorage.getItem(key);
    return json === null ? null : { value: JSON.parse(json) };
  } catch {
    return null;
  }"#⟩,
  ⟨"dom_write_json", [.text, .snapshot], .unit,
    .statements ["key", "value"] r#"  try {
    localStorage.setItem(key, JSON.stringify(value));
  } catch {
    // Unavailable browser storage does not stop the application.
  }"#⟩
]

def Shape.contract : Shape → String
  | .unit => "unit"
  | .u32 => "u32"
  | .i32 => "i32"
  | .f64 => "f64"
  | .bool => "bool"
  | .text => "text"
  | .optionalText => "?text"
  | .snapshot => snapshotContract
  | .optionalSnapshot => "?" ++ snapshotContract
  | .result ok => "result(" ++ ok.contract ++ ",{name:text})"
  | .eventCallback => "fn(&mut state,{raw:u32})"
  | .timerCallback => "fn(&mut state)"
  | .fetchCallback => "fn(&mut state,result(text,{name:text}))"
  | .functionHandle => "{raw:u32}"

def Shape.guardName : Shape → String
  | .unit => "unit"
  | .u32 => "u32"
  | .i32 => "i32"
  | .f64 => "f64"
  | .bool => "bool"
  | .text => "text"
  | .optionalText => "optionalText"
  | .snapshot => "snapshot"
  | .optionalSnapshot => "optionalSnapshot"
  | .result ok => "result(" ++ ok.guardName ++ ")"
  | .eventCallback => "eventCallback"
  | .timerCallback => "timerCallback"
  | .fetchCallback => "fetchCallback"
  | .functionHandle => "functionHandle"

def Call.wrapper (call : Call) : String :=
  let guards := String.intercalate ", " (call.args.map Shape.guardName)
  s!"export const {call.name} = boundary({call.native}, [{guards}], {call.result.guardName});\n"

/-- `null`, or `{ value }` holding a snapshot. Storage that is missing,
    unreadable or malformed reads as `null`. -/
def optionalSnapshotGuard : GuardFn :=
  ⟨"optionalSnapshot", false, .recover "value" (.named "snapshot")⟩

/-- Every guard `dom-checked.mjs` defines. -/
def guards : Table := baseGuards ++ recordGuards ++ entries [optionalSnapshotGuard]

/-- Deep enough for every guard: `optionalSnapshot` → `snapshot` →
    `savedTask` → `u32`. -/
def guardFuel : Nat := 8

def Shape.guardRun (s : Shape) (v : JsVal) : Option Outcome :=
  match s with
  | .result ok => do
    let g ← guards.lookup "result"
    runFn guards (guards.lookup ok.guardName) guardFuel g v
  | s => do
    let g ← guards.lookup s.guardName
    runFn guards none guardFuel g v

/-- Shapes whose guard returns the value unchanged. -/
def Shape.plain : Shape → Bool
  | .result _ | .optionalSnapshot => false
  | _ => true

/-- Every shape `guardRun` can be asked about by name. -/
def guardShapes : List Shape :=
  let plain : List Shape := [.unit, .u32, .i32, .f64, .bool, .text, .optionalText, .snapshot,
    .optionalSnapshot, .eventCallback, .timerCallback, .fetchCallback, .functionHandle]
  plain ++ (plain.filter (·.plain)).map .result

/-- One case for `tools/browser_guards_diff.mjs`: `{"shape": guardName, "value": v}` gives
    `{"reject": true}`, `{"accept": v}` or `{"stuck": true}`. -/
def runGuardCase (line : String) : Except String Lean.Json := do
  let j ← Lean.Json.parse line
  let name ← j.getObjValAs? String "shape"
  let some shape := guardShapes.find? (·.guardName == name) | throw s!"unknown shape {name}"
  let v ← JsVal.fromJson (← j.getObjVal? "value")
  return match shape.guardRun v with
    | some .reject => Lean.Json.mkObj [("reject", Lean.Json.bool true)]
    | some (.accept out) => Lean.Json.mkObj [("accept", out.toJson)]
    | none => Lean.Json.mkObj [("stuck", Lean.Json.bool true)]

/-- One case for `tools/browser_storage_diff.mjs`: `{"print": v}` gives
    `{"text": t}` or `{"none": true}`; `{"parse": t}` gives `{"value": v}`,
    `{"syntax": true}` or `{"unmodelled": true}`. -/
def runJsonCase (j : Lean.Json) : Except String Lean.Json := do
  match j.getObjVal? "print" with
  | .ok v =>
    return match Storage.print (← JsVal.fromJson v) with
      | some text => Lean.Json.mkObj [("text", Lean.Json.str (String.ofList text))]
      | none => Lean.Json.mkObj [("none", Lean.Json.bool true)]
  | .error _ =>
    let text ← j.getObjValAs? String "parse"
    return match Storage.parse text.toList with
      | .ok v => Lean.Json.mkObj [("value", v.toJson)]
      | .error .syntax => Lean.Json.mkObj [("syntax", Lean.Json.bool true)]
      | .error .unmodelled => Lean.Json.mkObj [("unmodelled", Lean.Json.bool true)]

partial def guardLoop (stdin stdout : IO.FS.Stream) : IO UInt32 := do
  let line ← stdin.getLine
  if line.isEmpty then return 0
  let out := match (if line.startsWith "{\"shape\"" then runGuardCase line
      else Lean.Json.parse line >>= runJsonCase) with
    | .ok out => out
    | .error err => Lean.Json.mkObj [("error", Lean.Json.str err)]
  stdout.putStrLn out.compress
  stdout.flush
  guardLoop stdin stdout

def js := "// Generated from BrowserBoundary.lean and BrowserPlatform.lean.\n" ++
  "import { bindDom } from './dom-idl.mjs';\n\n" ++
  BrowserPlatform.runtime ++
r#"function boundary(call, params, result) {
  return (...args) => {
    checked(args.length, args.length === params.length, "arity");
    return result(call(...params.map((guard, i) => guard(args[i]))));
  };
}
"# ++ tableJs guards ++ "\n" ++ String.intercalate "\n" (calls.map Call.wrapper)

def bindings : Lean.Json := Lean.Json.mkObj [
  ("owned_collections", Lean.toJson true),
  ("readable_locals", Lean.toJson true),
  ("compact_locals", Lean.toJson true),
  ("export_only", Lean.toJson (["mount", "unmount"] : List String)),
  ("callback_state", Lean.toJson "mount"),
  ("imports", Lean.Json.mkObj (calls.map fun call =>
    (call.name, Lean.toJson (["./dom-checked.mjs", call.name] : List String)))),
  ("host_signatures", Lean.Json.mkObj (calls.map fun call =>
    (call.name, Lean.Json.arr #[Lean.toJson (call.args.map Shape.contract), Lean.toJson call.result.contract])))
]

def entry :=
  "// Generated launcher for the browser Rust workspace.\n" ++
  "import { mount, unmount } from './todo-dom.mjs';\n" ++
  "import { start } from './dom-checked.mjs';\n" ++
  "export const stop = start(mount, unmount);\n"

end BrowserBoundary

def main : List String → IO UInt32
  | ["js"] => do IO.print BrowserBoundary.js; return 0
  | ["entry"] => do IO.print BrowserBoundary.entry; return 0
  | ["guards"] => do
    IO.print (BrowserBoundary.tableJs BrowserBoundary.guards)
    IO.println s!"export \{ {", ".intercalate (BrowserBoundary.guards.map (·.1))} };"
    IO.println s!"export const shapes = {Lean.toJson (BrowserBoundary.guardShapes.map (·.guardName)) |>.compress};"
    return 0
  | ["check-guards"] => do BrowserBoundary.guardLoop (← IO.getStdin) (← IO.getStdout)
  | ["bindings"] => do IO.println BrowserBoundary.bindings.compress; return 0
  | _ => return 2
