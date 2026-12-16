import Concise.ConstructiveScopeCompleteness
namespace Concise.NatOrderProbe

abbrev transOrd : Std.TransOrd Nat where
  eq_swap {x y} := (Nat.compare_swap y x).symm
  isLE_trans {_x _y _z} hxy hyz :=
    Nat.isLE_compare.mpr (Nat.le_trans (Nat.isLE_compare.mp hxy) (Nat.isLE_compare.mp hyz))

#print axioms transOrd
#print axioms Nat.compare_swap
#print axioms Nat.isLE_compare
end Concise.NatOrderProbe
