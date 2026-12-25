import JsCore
open JsCore
theorem dense_brand (props : List (Name × Value)) :
    isArrayValue [.dense props] (.ref 0) = .ok true := rfl
theorem record_not_array (props : List (Name × Value)) :
    isArrayValue [.record props] (.ref 0) = .ok false := rfl
theorem typed_array_not_array (bytes : List Nat) :
    isArrayValue [.bytes bytes] (.ref 0) = .ok false := rfl
theorem error_not_array (ctor : Ctor) :
    isArrayValue [.error ctor] (.ref 0) = .ok false := rfl
theorem invalid_heap_reference_not_admitted :
    isArrayValue [] (.ref 0) = .error .stuck := rfl
