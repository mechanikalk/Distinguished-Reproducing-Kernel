import OPTrioWindow

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- The product of the original marks already bounds a simultaneous
    contact if one exists. Replace one prime mark at a time by
    any prime shared with its cofactor. Repeated choices are allowed. -/
theorem op_trio_bound {S : X → Prop} (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e d) (prod : OPRowProduct Q e o S h v)
    (pick : ∀ p, S p → ∃ q, OPNestRead Q e o d b p q)
    (hit : OPDivisorContact Q e o d b S m) :
    ∃ y, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ Within Q e o y v ∧
      OPDivisorContact Q e o d b S y := by
  refine op_row_induct prod (fun U _ z =>
    (∀ p, U p → ∃ q, OPNestRead Q e o d b p q) → OPDivisorContact Q e o d b U m →
    ∃ y, rc_count Q e o y ∧ (¬ SameRow Q y o) ∧ Within Q e o y z ∧
      OPDivisorContact Q e o d b U y) ?_ ?_ pick hit
  · intro U _ z empty _ ze _ _
    exact ⟨e,count_one w,am_one_live w,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ze)⟩,fun p _ up => (empty p up).elim⟩
  intro U R p i j z u up hp drop _ ih _ pz choose meet
  obtain ⟨q,pq⟩ := choose p up
  obtain ⟨c,hc,cq,_⟩ := meet p q up pq
  obtain ⟨x,a,n,hx,_,_,xp,xx,ae,pn⟩ := pq.2.2
  have cx := ((op_trio_below w pq.1 hx xp xx ae pq.2.1 pn hc.1).mpr cq).1
  obtain ⟨g,hg,_,xg⟩ := xp
  have sub : ∀ r, R r → U r := fun r rr => ((drop r).mp rr).1
  obtain ⟨y,hy,ny,yz,pass⟩ := ih (fun r rr => choose r (sub r rr))
    (fun r t rr => meet r t (sub r rr))
  obtain ⟨l,hl,cy⟩ := cd_mul w hc.1 hy
  refine ⟨l,hl,aq_live w cy hc.2.1 ny,
    op_mul_limits w hp hy (within_trans w cx ⟨g,hg,xg⟩) yz cy pz,?_⟩
  intro r t ur rt
  rcases hs_row_cases w r p with rp|diff
  · exact ⟨c,hc,cd_move w cq am_refl (op_nest_same w two (am_rev rp) pq rt),y,hy,cy⟩
  obtain ⟨a,ha,at',ay⟩ := pass r t ((drop r).mpr ⟨ur,diff⟩) rt
  exact ⟨a,ha,at',cd_trans w ay ⟨c,hc.1,aq_comm w cy (cd_axis w hy)⟩⟩

#print axioms op_trio_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
