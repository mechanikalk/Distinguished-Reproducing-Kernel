import RHDefectCommutation
import RHShortMirror
import RHCompactLabel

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}

/-- A unit trace recognizes the exact compact label. Commutation also
    permits an orthogonal mirror, distinguished here by the pairing. -/
theorem mirror_projection_test (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (mir : hs_mirror Q e o f (e,x) (e,y)) :
    (CarrierTrace Q e o f (Chain (Projector Q e o true (e,x)) (Projector Q e o true (e,y))) e ↔
      ∃ r, K x x r ∧ K x y r) ∧
    (ProjectorsCommute Q e o true (e,x) (e,y) ↔ BracketSpread Q e o f true (e,x) (e,y) o) ∧
    (ProjectorsCommute Q e o true (e,x) (e,y) ↔ hs_pair Q e o true e x e y o ∨
      ∃ r, K x x r ∧ K x y r) := by
  obtain ⟨q,a,read⟩ := hs_affine_compact w x y
  have pair := ((gram_read (A₁:=(e,x)) (A₂:=(e,y)) w).mp read).1
  have unit := gram_unit (A₁:=(e,x)) (A₂:=(e,y)) w pin read
  have good := label_unit w pin k' mir read
  obtain ⟨comm,alt⟩ := compact_commute (A:=(e,x)) (B:=(e,y)) w pin read
  have one : e = a ↔ q = o := by
    constructor
    · intro eq
      cases eq
      exact unit.mp pair
    intro eq
    exact gram_unique w pin (unit.mpr eq) pair
  exact ⟨(projector_pair_trace w pin pair).trans (one.trans good.symm),comm,
    (comm.trans alt).trans ⟨fun h => h.imp (fun h => h) good.mpr,fun h => h.imp (fun h => h) good.mp⟩⟩

/-- A normalized point and its mirror, without any equality test. -/
def DefectPairPoint (Q : X → X → Prop) (e o f a b c x y : X) :=
  ∃ u v j k, am_mul Q e o u a b ∧ am_mul Q e o v a c ∧
    am_star Q e o u j ∧ am_star Q e o v k ∧
    hp_coords Q e o f (e,u,v) x ∧ hp_coords Q e o f (e,j,k) y

theorem defect_pair_point (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (rb : Aligned Q e b) (rc : Aligned Q e c) :
    ∃ x y, DefectPairPoint Q e o f a b c x y := by
  obtain ⟨u,ub⟩ := ap_divide w ra rb na
  obtain ⟨v,vc⟩ := ap_divide w ra rc na
  obtain ⟨j,rj,uj,_⟩ := am_star_total w (ad_axis w ub)
  obtain ⟨k,rk,vk,_⟩ := am_star_total w (ad_axis w vc)
  obtain ⟨x,ax⟩ := hp_coords_total w (A:=(e,u,v)) ⟨am_unit,ad_axis w ub,ad_axis w vc⟩
  obtain ⟨y,by'⟩ := hp_coords_total w (A:=(e,j,k)) ⟨am_unit,rj,rk⟩
  exact ⟨x,y,u,v,j,k,ub,vc,uj,vk,ax,by'⟩

theorem pair_compact_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ra : Aligned Q e a) (na : ¬ SameRow Q a o) (h : DefectPairPoint Q e o f a b c x y) :
    hs_mirror Q e o f (e,x) (e,y) ∧
    ((∃ r, K x x r ∧ K x y r) ↔ CompactLabel Q e o f K a b c) := by
  obtain ⟨u,v,j,k,ub,vc,uj,vk,ax,by'⟩ := h
  have mir : hs_mirror Q e o f (e,x) (e,y) := ⟨u,v,j,k,ax,by',am_star_one,uj,vk⟩
  obtain ⟨q,t,read⟩ := hs_affine_compact w x y
  have mu : hp_smul Q e o a (e,u,v) (a,b,c) := ⟨am_one_right w ra,aq_comm w ub ra,aq_comm w vc ra⟩
  have old : MirrorReading Q e o f e u v q := ⟨e,j,k,x,y,t,⟨am_star_one,uj,vk⟩,ax,by',read⟩
  obtain ⟨q',other⟩ := mirror_exists w ra na (am_closed w ub ra) (am_closed w vc ra)
  have eq := mirror_value w pin na mu old other
  subst q'
  exact ⟨mir,(label_unit w pin k' mir read).trans (label_iff w pin k' na other).symm⟩

#print axioms mirror_projection_test
#print axioms DefectPairPoint
#print axioms defect_pair_point
#print axioms pair_compact_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
