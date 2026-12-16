import OrderEntry

/-! Conjugation on the field plane moves both inputs and output of the compact
comparison. The same motion preserves the table read back from the comparison.
The countable example below uses the field of the ordered tower. -/

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

namespace Concise.FieldModel.SymmetryReview

open ClaudeModel ClaudeModel.Fld
open NativeIncidenceDiagram.LocalBook.Profile.Seed (Agree)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Probes (Entries)

variable {F : Type} [Fld F]

def mirror (x : Pt F) : Pt F := (x.1†, x.2†)

theorem mirror_twice (x : Pt F) : mirror (mirror x) = x :=
  pair_eq (cjJ x.1) (cjJ x.2)

theorem mirror_compact (x y : Pt F) :
    compactPoint (mirror x) (mirror y) = mirror (compactPoint x y) := by
  have step : 𝟙 + h (mirror x) (mirror y) = (𝟙 + h x y)† := by
    unfold h
    rw [cjA, cj1, cjA, cjM, cjM]
    rfl
  let a := 𝟙 + h x y
  unfold compactPoint
  rw [step]
  apply pair_eq _ cj0.symm
  change (a† * a†) * a† = ((a * a) * a)†
  rw [cjM, cjM]

theorem mirror_entries (x y z : Pt F) :
    Entries compactPoint x y z ↔ Entries compactPoint (mirror x) (mirror y) (mirror z) := by
  unfold Entries
  rw [mirror_compact]
  exact ⟨congrArg mirror, fun eq =>
    (mirror_twice _).symm.trans ((congrArg mirror eq).trans (mirror_twice _))⟩

theorem mirror_joint (x y z : Pt F) :
    let R := JointRead (Entries (compactPoint (F:=F))) pe pf po
    R x y z ↔ R (mirror x) (mirror y) (mirror z) := by
  have back := (ReflectionExamples.model_frame F).1.read
  exact (back x y z).symm.trans ((mirror_entries x y z).trans (back _ _ _))

/- The comparison at ((i - 1, 0), e) is (-i, 0). Reflecting the first
input keeps e fixed and forces a different output. -/
theorem moved_output :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let J := mirror (F:=Euclid.Complex)
    ∃ x z, K x pe z ∧ K (J x) pe (J z) ∧ J z ≠ z ∧ ¬ K (J x) pe z := by
  intro K J
  obtain ⟨i,sq,cj,ne⟩ := Euclid.phase
  let x : Pt Euclid.Complex := (-𝟙 + i, 𝟘)
  let z : Pt Euclid.Complex := (i†, 𝟘)
  have cell : K x pe z := by
    have sum : 𝟙 + h x pe = i := by
      rw [h_pe]
      change 𝟙 + (-𝟙 + i) = i
      rw [← addA, addN, zero_add]
    change compactPoint x pe = z
    unfold compactPoint
    rw [sum]
    apply pair_eq _ rfl
    change i * i * i = i†
    rw [sq, neg_mul, one_mul, cj]
  have fixed : J pe = pe := pair_eq cj1 cj0
  have next : K (J x) pe (J z) := by
    have q : K (J x) (J pe) (J z) := (mirror_entries x pe z).mp cell
    rw [fixed] at q
    exact q
  have diff : J z ≠ z := fun eq =>
    ne ((congrArg Prod.fst eq).symm.trans (cjJ i))
  exact ⟨x,z,cell,next,diff,fun same => diff (Eq.trans (Eq.symm next) same)⟩

theorem moving_return :
    let K := Entries (compactPoint (F:=Euclid.Complex))
    let J := mirror (F:=Euclid.Complex)
    (∀ x, J (J x) = x) ∧ J pe = pe ∧ J pf = pf ∧ J po = po ∧
    (∃ x, J x ≠ x) ∧
    (∀ x y z, K x y z ↔ K (J x) (J y) (J z)) ∧
    Agree K (JointRead K pe pf po) ∧
    (∀ x y z, JointRead K pe pf po x y z ↔ JointRead K pe pf po (J x) (J y) (J z)) := by
  obtain ⟨_,z,_,_,ne,_⟩ := moved_output
  exact ⟨mirror_twice,pair_eq cj1 cj0,pair_eq cj0 cj1,pair_eq cj0 cj0,⟨z,ne⟩,
    mirror_entries,(ReflectionExamples.model_frame Euclid.Complex).1.read,mirror_joint⟩

#print axioms mirror
#print axioms mirror_twice
#print axioms mirror_compact
#print axioms mirror_entries
#print axioms mirror_joint
#print axioms moved_output
#print axioms moving_return

end Concise.FieldModel.SymmetryReview
