import RHEdge
import RHNormalize
import RHWeight
import RHOrbit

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

/-- Separate the scalar into a positive scale and an action central
    on both tables. Centrality alone suffices for the uniqueness test. -/
def Direction (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (p a c : X) : Prop :=
  ro_positive Q e o a ∧ am_mul Q e o a c p ∧
    hs_central K (am_mul Q e o c) ∧ hs_central L (am_mul Q e o c)

theorem direction_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (np : ¬ SameRow Q p o) (pn : NormAt Q e o p n) :
    ∃ a c, Direction Q e o K L p a c ∧ am_mul Q e o a a n ∧ NormAt Q e o c e ∧
      ∀ b d, Direction Q e o K L p b d → b = a ∧ d = c := by
  obtain ⟨_,pt,_⟩ := id pn
  obtain ⟨a,c,pa,aa,ac,unit,unique⟩ := normalize w pin (am_star_axis w pt) np pn
  obtain ⟨u,cu,m⟩ := id unit
  refine ⟨a,c,⟨pa,ac,(unit_central_both w k' l' cu).mp m⟩,aa,unit,?_⟩
  rintro b d ⟨pb,bd,ck,cl⟩
  obtain ⟨_,de⟩ := ck.1.total e
  obtain ⟨v,_,dv,_⟩ := am_star_total w (ad_axis w de)
  exact unique b d pb bd ⟨v,dv,(unit_central_both w k' l' dv).mpr ⟨ck,cl⟩⟩

/-- For p = 1 + i the positive normalization has square i. This step
    needs no analytic choice of an angle or of a square-root branch. -/
theorem first_square_turn (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (ei : IntrinsicSum Q e i p) (pa : ro_positive Q e o a)
    (ac : am_mul Q e o a c p) (unit : NormAt Q e o c e) :
    am_mul Q e o c c i := by
  have ri := turn_axis w hi
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  obtain ⟨t,et⟩ := (an_group w).reversible.toProbeSum.total e j
  have pt := ap_star_add w am_star_one ij ei et
  obtain ⟨d,cd,one⟩ := unit
  have ad := mul_star w ac (ro_self w pa.1) cd pt
  obtain ⟨_,it,_⟩ := am_total w ri t
  have ip := am_move w it am_refl am_refl ((an_group w).single
    (ag_distrib w et (am_one_right w ri) (turn_star w hi ij).2 it) (an_swap w ei))
  obtain ⟨_,ia,_⟩ := am_total w ri a
  obtain ⟨r,id',_⟩ := am_total w ri d
  have ar := az_exchange w ia (aq_comm w ia (ad_axis w ac)) ad id' ip
  have rc := (am_cancel w pa.2 ar ac).mpr am_refl
  exact am_compose w (am_move w id' am_refl am_refl rc) (am_reverse w one)
    (am_one_right w ri)

theorem first_direction (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ p n a c, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧
      PrimeEquation Q e o i p ∧ NormAt Q e o p n ∧
      Direction Q e o K L p a c ∧ am_mul Q e o a a n ∧ am_mul Q e o c c i ∧
      ¬ Gaussian Q e o i c := by
  obtain ⟨p,n,ei,two,pn,hp⟩ := first_atom w hi
  obtain ⟨a,c,dir,aa,unit,_⟩ := direction_unique w pin k' l' hp.2.1 pn
  have square := first_square_turn w hi ei dir.1 dir.2.1 unit
  refine ⟨p,n,a,c,ei,two,(prime_iff_atom w hi).mpr hp,pn,dir,aa,square,?_⟩
  intro gc
  obtain ⟨b,bb,_,_,_,_,_,no⟩ := outside_lattice w hi k' l'
  apply no
  apply (phase_lattice w hi k' l' b).mpr
  rcases rr_square_split w square bb with same|neg
  · exact gaussian_move w gc same
  exact gaussian_neg w gc neg

#print axioms direction_unique
#print axioms first_square_turn
#print axioms first_direction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
