import JsCore
open JsCore
example : ownArrayIndex "4294967294" = some 4294967294 := rfl
example : ownArrayIndex "4294967295" = none := rfl
example : ownArrayIndex "01" = none := rfl
example : ownArrayIndex "-0" = none := rfl
example : ownArrayIndex "0" = some 0 := rfl
example : recordOwnKeys [.record [("a", .num 1), ("a", .num 2)]] (.ref 0) = .error .stuck := rfl
example : recordOwnKeys [.dense []] (.ref 0) = .error .stuck := rfl
example : recordOwnKeys [] .null = .error .thrown := rfl
