import RHFrameOrbit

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
variable {R S T : X → X → Prop} {A B C E F G H I J N U V W Y Z : X}

/-- Record a comparison symmetry fixing u by its action on v.
    No phase condition is part of this test. -/
def FixLabel (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (u v : X) (R : X → X → Prop) (a : X) :=
  TableAction K R ∧ R u u ∧ ∃ y, R v y ∧ am_mul Q e o a v y

theorem action_chain (r : TableAction K R) (s : TableAction K S) : TableAction K (Chain R S) := by
  constructor
  · intro x
    obtain ⟨y,xy⟩ := r.total x
    obtain ⟨z,yz⟩ := s.total y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := s.onto z
    obtain ⟨x,xy⟩ := r.onto y
    exact ⟨x,y,xy,yz⟩
  · rintro _ _ _ _ a b ⟨j,h,g⟩
    exact ⟨j,r.respects a am_refl h,s.respects am_refl b g⟩
  rintro _ _ _ _ ⟨p,xp,pu⟩ ⟨q,yq,qv⟩ z
  exact (r.compares xp yq z).trans (s.compares pu qv z)

theorem fix_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : PlaneFrame Q e o n u v)
    (a' : FixLabel Q e o K u v R a) (b' : FixLabel Q e o K u v R b) : a = b := by
  obtain ⟨r,_,p,rp,ap⟩ := a'
  obtain ⟨_,_,q,rq,bq⟩ := b'
  have pq := (hs_action_linear w k' l' r).2.1 rp rq
  obtain ⟨i,ai,_⟩ := am_total w (ad_axis w ap) n
  obtain ⟨j,bj,_⟩ := am_total w (ad_axis w bq) n
  have ij := ap_unique w (ap_compat w (ap_linear w s.2.2.1 ap ai) pq am_refl am_refl)
    (ap_linear w s.2.2.1 bq bj)
  exact pin (rw_exact pin (ad_axis w bq))
    ((am_cancel w s.1 (aq_comm w ai s.2.1.1) (aq_comm w bj s.2.1.1)).mpr ij)

theorem fix_classify (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : PlaneFrame Q e o n u v) (r : TableAction K R) (fix : R u u) :
    ∃ a, NormAt Q e o a e ∧ FixLabel Q e o K u v R a ∧
      ∀ b, FixLabel Q e o K u v R b → b = a := by
  obtain ⟨y,vy⟩ := r.total v
  obtain ⟨keep,_⟩ := hs_action_linear w k' l' r
  have t : PlaneFrame Q e o n u y := ⟨s.1,s.2.1,keep vy vy s.2.2.1,keep fix vy s.2.2.2⟩
  obtain ⟨a,unit,ay⟩ := frame_phase w s t
  have h : FixLabel Q e o K u v R a := ⟨r,fix,y,vy,ay⟩
  exact ⟨a,unit,h,fun _ g => fix_unique w pin k' l' s g h⟩

theorem fix_realize (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (s : PlaneFrame Q e o n u v) (unit : NormAt Q e o a e) :
    ∃ R, FixLabel Q e o K u v R a ∧ TableAction L R ∧
      ∀ S, FixLabel Q e o K u v S a → Equivalent S R := by
  obtain ⟨b,ab,prod⟩ := unit
  obtain ⟨y,ay,_⟩ := am_total w (am_star_axis w ab) v
  have t := frame_twist w s ⟨b,ab,prod⟩ ay
  obtain ⟨R,r,h,ru,rv⟩ := frame_action w k' l' s t
  refine ⟨R,⟨r,ru,y,rv,ay⟩,h,?_⟩
  rintro S ⟨g,su,z,sv,az⟩
  have sy := g.respects am_refl ((hs_point_rows w k' l' z y).2.mp
    (am_congr w az ay am_refl am_refl)) sv
  exact frame_action_unique w k' l' t g r su sy ru rv

theorem fix_compose (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (r : FixLabel Q e o K u v R a) (s : FixLabel Q e o K u v S b)
    (ab : am_mul Q e o a b c) : FixLabel Q e o K u v (Chain R S) c := by
  obtain ⟨r,ru,p,rp,ap⟩ := r
  obtain ⟨s,su,q,sq,bq⟩ := s
  obtain ⟨z,pz⟩ := s.total p
  exact ⟨action_chain r s,⟨u,ru,su⟩,z,⟨p,rp,pz⟩,
    am_compose w ab bq ((hs_action_linear w k' l' s).2.2.2 sq pz ap)⟩

#print axioms FixLabel
#print axioms action_chain
#print axioms fix_unique
#print axioms fix_classify
#print axioms fix_realize
#print axioms fix_compose
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
