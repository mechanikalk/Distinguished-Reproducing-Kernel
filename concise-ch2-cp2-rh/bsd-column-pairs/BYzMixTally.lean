import BYzSum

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Read one common count by summing the separate label counts.
    The initial range is empty and the final range contains all hits. -/
theorem byz_tally (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (labels : BCvLabel Q e o p m C R)
    (piece : ∀ t, rc_count Q e o t → Smaller Q e o t p → ∀ V : X → Prop,
      (∀ h, rc_count Q e o h → ¬ SameRow Q h o → Within Q e o h m →
        (V h ↔ C h ∧ R h t)) →
      ∀ c j, CountRead Q e o V m c j → F t c)
    (read : CountRead Q e o C m a i) : BYzSum Q e o p F a := by
  refine rc_induct hp (fun u => Within Q e o u p → ∀ V : X → Prop,
    BCvPrefix Q e o u m C R V → ∀ a i, CountRead Q e o V m a i → BYzSum Q e o u F a)
    ?_ ?_ (bo_inside w) C (bcv_tally_full labels) a i read
  · intro u uo _ V pre a i scan
    exact byz_start uo (bcv_tally_empty w uo pre scan)
  intro t u ht prev tu up V pre a i scan
  obtain ⟨W,Y,b,c,j,k,pw,py,left,right,bc⟩ := bcv_tally_split w labels ht tu pre scan
  have before := prev (within_trans w ⟨e,count_one w,tu⟩ up) W pw b j left
  have tp := bh_up w ⟨e,count_one w,am_one_live w,tu⟩ up
  exact byz_next w ht tu before (piece t ht tp Y py c k right) bc

#print axioms byz_tally
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
