import NativeProfileInteger

/-! The same syntax can be read in both profiles. Transport the
cross-product tests directly, keeping the entire code unchanged. -/
set_option genInjectivity false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x : X} {a b c p : Y}

namespace Covers
variable (d : Covers Q e f i R a b c) (h : Three Q e f i) (k : Three R a b c)
include d h k

theorem code_test (z : GaussianCode) (m n r : IntegerTerm) :
    PointCode.Test Q e f z m n r ↔ PointCode.Test R a b z m n r :=
  and_congr (d.int_equal h k _ _) (d.int_equal h k _ _)

theorem eval (t : GaussianTerm) (z : GaussianCode) :
    PointEval Q e f t z ↔ PointEval R a b t z := by
  induction t generalizing z with
  | zero => exact d.code_test h k z _ _ _
  | one => exact d.code_test h k z _ _ _
  | imag => exact d.code_test h k z _ _ _
  | neg _ ih => exact exists_congr fun u => and_congr (ih u) (d.code_test h k z _ _ _)
  | add _ _ ih jh =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ih u) (and_congr (jh v) (d.code_test h k z _ _ _))
  | mul _ _ ih jh =>
    exact exists_congr fun u => exists_congr fun v =>
      and_congr (ih u) (and_congr (jh v) (d.code_test h k z _ _ _))
  | inv _ ih =>
    exact exists_congr fun u => and_congr (ih u)
      (and_congr (not_congr (d.code_test h k u _ _ _)) (d.code_test h k ⟨1,0,0⟩ _ _ _))

theorem positive (z : GaussianCode) : PointPositive Q e f z ↔ PointPositive R a b z :=
  and_congr (d.int_less h k _ _) (d.int_equal h k _ _)

theorem near (z w : GaussianCode) (n : Nat) :
    PointNear Q e f z w n ↔ PointNear R a b z w n :=
  d.int_less h k _ _

theorem encoded (l : Link Q e f i R a b c x p) (z : GaussianCode) :
    PointEncoded Q e f i z x ↔ PointEncoded R a b c z p :=
  exists_congr fun t => and_congr (d.eval h k t z) ⟨l.draw h k,l.flip.draw k h⟩

#print axioms code_test
#print axioms eval
#print axioms positive
#print axioms near
#print axioms encoded
end Covers
end Concise.NativeIncidenceDiagram.LocalBook.Profile
