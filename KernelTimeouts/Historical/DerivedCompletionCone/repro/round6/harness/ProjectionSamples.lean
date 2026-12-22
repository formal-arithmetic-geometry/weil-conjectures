import Natural

namespace ZeroDiagram

example [ZM] (X Y : SH) (x : X.Carrier) :
    ((pair (identity X) (ZM.zero X Y)).toFun x).2 = (ZM.zero X Y).toFun x := rfl

example [ZM] (X Y : SH) (x : X.Carrier) :
    ((pair (ZM.zero X Y) (identity X)).toFun x).1 = (ZM.zero X Y).toFun x := rfl

end ZeroDiagram
