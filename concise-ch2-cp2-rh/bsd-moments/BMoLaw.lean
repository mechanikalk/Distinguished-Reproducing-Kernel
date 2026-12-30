import BMoDown
import BMoOrdered

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- All clauses refer to the same row. In the last clause compare
    subtracting a stopped layer before and after the j passes. -/
def BMoLaw (Q : X → X → Prop) (e o : X) (G : X → X → Prop) : Prop :=
  (BOThin Q e o (BODiv Q e o G) → BMoFar Q e o G ∧ (BMoSide Q e o G → BOThin Q e o G)) ∧
  (∀ j H, ¬ SameRow Q j o → BOFades Q e o G j → BOData Q e o H → BOFades Q e o H j →
    (∀ n a b, rc_count Q e o n → ¬ SameRow Q n o → H n a → G n b → Within Q e o a b) →
      BOAgree Q e o H G) ∧
  ∀ s W, BInStack Q e o (BAOnes Q e) s W →
    (BOThin Q e o (BSzRest Q e o W G) ↔ BOThin Q e o G) ∧
    (∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
      ∀ j, ¬ SameRow Q j o → BOFades Q e o G j →
        ∀ H, BORepeat Q e o (BSzRest Q e o W G) j H → BMoLossAt Q e o k H) ∧
    ∀ j, ¬ SameRow Q j o → BOFades Q e o G j →
      (∀ H, BORepeat Q e o G j H → BOThin Q e o (BSzRest Q e o W H)) ∧
      (∀ H, BORepeat Q e o (BSzRest Q e o W G) j H → BMoLoss Q e o H) ∧
        ¬ BOFades Q e o (BSzRest Q e o W G) j

theorem bmo_law (w : rw_marked Q e o f M D P) (data : BOData Q e o G) :
    BMoLaw Q e o G := by
  refine ⟨?_,fun _ _ nj fade lo small => bmo_ordered w lo data nj small fade,?_⟩
  · intro thin
    have far := bmo_far w data (bmo_swing w data thin)
    exact ⟨far,bmo_down w data far⟩
  intro s W stack
  refine ⟨bsz_thin w stack data,bmo_loss_uniform w stack data,?_⟩
  intro j nj fade
  refine ⟨?_,bmo_loss w stack data nj fade⟩
  intro H path
  exact (bsz_thin w stack (bo_layer w data path).2).mpr
    ((bo_replace w data data (fun n _ _ hn nn => data.2.2 n n _ _ hn nn am_refl)
      path am_refl).mp fade)

/-- Transfer the sharpened implication to every fixed active slice
    of the original row, including slices with negative coefficient. -/
theorem bmo_slice (w : rw_marked Q e o f M D P)
    (active : BSlActive Q e o F G i d a)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (dt : CountDvd Q e o d t) :
    BMoLaw Q e o (BSlSlice Q e o d t G) ∧
    ∀ l, IntrinsicSum Q i e l → BOFades Q e o F l →
      BMoFar Q e o (BSlSlice Q e o d t G) ∧
      (BMoSide Q e o (BSlSlice Q e o d t G) → BOFades Q e o F i) := by
  obtain ⟨dst,_,transfer,_⟩ := active.2.2.2.2 t ht nt dt
  have law := bmo_law w dst
  refine ⟨law,?_⟩
  intro l il fade
  have step := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have thin := (bo_replace w dst dst (fun n _ _ hn nn => dst.2.2 n n _ _ hn nn am_refl)
    (bo_more (bo_begin am_refl) step) am_refl).mp ((transfer e l (count_one w) il).mpr fade)
  obtain ⟨far,down⟩ := law.1 thin
  exact ⟨far,fun side =>
    (transfer o i (rc_null am_refl) ((rc_add_zero w am_refl).mpr am_refl)).mp
      ⟨_,bo_begin am_refl,down side⟩⟩

#print axioms BMoLaw
#print axioms bmo_law
#print axioms bmo_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
