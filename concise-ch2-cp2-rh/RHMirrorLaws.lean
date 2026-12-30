import RHMirrorDistance
import RHTranspose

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

/-- At every nonzero reference on the axis, one pair of opposite
    quarter-turns tests all scalar ratios, including the zero ratio.
    Swapping the probes leaves the distance test unchanged. -/
def MirrorLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  (∀ x y a, ap_value Q e o x y a → (SymmetricRead Q K L x y ↔ am_star Q e o a a)) ∧
  ∀ i c, Turn Q e o i → Aligned Q e c → ¬ SameRow Q c o →
    ∃ j p q, am_star Q e o i j ∧ am_mul Q e o c i p ∧ am_mul Q e o c j q ∧
      IntrinsicSum Q p q o ∧ SymmetricRead Q K L c c ∧ ¬ SymmetricRead Q K L p c ∧
      ∀ x, Aligned Q e x →
        (SymmetricRead Q K L x c ↔ EqualDistances Q e o x p q) ∧
        (SymmetricRead Q K L x c ↔ EqualDistances Q e o x q p) ∧
        ∃ a, am_mul Q e o c a x ∧ (∀ b, am_mul Q e o c b x → b=a) ∧
          (SymmetricRead Q K L x c ↔ am_star Q e o a a)

theorem mirror_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    MirrorLaws Q e o K L := by
  refine ⟨fun _ _ _ => transpose_real w k' l',?_⟩
  intro i c hi rc live
  have ri := turn_axis w hi
  obtain ⟨j,_,ij,_⟩ := am_star_total w ri
  obtain ⟨p,ci,_⟩ := am_total w rc i
  obtain ⟨q,cj,_⟩ := am_total w rc j
  have pq := ag_distrib w (turn_star w hi ij).1 ci cj (am_zero_right w rc)
  have yes := (transpose_ratio w k' l' live am_unit (am_one_right w rc)).mpr am_star_one
  obtain ⟨_,neg,sq⟩ := id hi
  have no := fun h => an_no_real_root w neg sq ((transpose_ratio w k' l' live ri ci).mp h)
  refine ⟨j,p,q,ij,ci,cj,pq,yes,no,?_⟩
  intro x rx
  obtain ⟨a,ac⟩ := ap_divide w rc rx live
  have ca := aq_comm w ac rc
  have ra := ad_axis w ac
  have test := transpose_ratio w k' l' live ra ca
  have dist := test.trans (mirror_distance w pin hi ij live ra ca ci cj).symm
  have flip : EqualDistances Q e o x p q ↔ EqualDistances Q e o x q p := by
    constructor
    · rintro ⟨d,u,v⟩
      exact ⟨d,v,u⟩
    rintro ⟨d,u,v⟩
    exact ⟨d,v,u⟩
  exact ⟨dist,dist.trans flip,a,ca,
    fun _ cb => pin (rw_exact pin ra) ((am_cancel w live cb ca).mpr am_refl),test⟩

theorem mirror_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, Origin Q o ∧ hs_shared Q e K L ∧ MirrorLaws Q e o K L ∧
      hs_member K L (MirrorLaws Q e o K L) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have laws := mirror_laws w pin k' l'
  exact ⟨e,o,K,L,ra_origin w,hs_at_pair sol pin,laws,(hs_member_rule sol _).mp laws⟩

#print axioms mirror_laws
#print axioms mirror_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
