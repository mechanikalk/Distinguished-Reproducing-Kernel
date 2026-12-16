import Concise.ConstructiveScopeCompleteness
namespace Concise.NatOrderProbe

def transOrd : Std.TransOrd Nat where
  eq_swap {x y} := (Nat.compare_swap y x).symm
  isLE_trans {x y z} hxy hyz :=
    Nat.isLE_compare.mpr (Nat.le_trans (Nat.isLE_compare.mp hxy) (Nat.isLE_compare.mp hyz))

#print axioms transOrd
#print axioms Nat.compare_swap
#print axioms Nat.isLE_compare
end Concise.NatOrderProbe
