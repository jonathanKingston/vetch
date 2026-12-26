import JsCore
open JsCore
theorem dense_brand (props : List (Name × Value)) :
    arrayValue [.dense props] (.ref 0) = true := rfl
theorem record_not_array (props : List (Name × Value)) :
    arrayValue [.record props] (.ref 0) = false := rfl
theorem typed_array_not_array (bytes : List Nat) :
    arrayValue [.bytes bytes] (.ref 0) = false := rfl
theorem error_not_array (ctor : Ctor) :
    arrayValue [.error ctor] (.ref 0) = false := rfl
theorem missing_heap_slot_has_no_array_brand :
    arrayValue [] (.ref 0) = false := rfl
theorem missing_heap_slot_has_no_length :
    getField [] (.ref 0) "length" = .error .stuck := rfl
