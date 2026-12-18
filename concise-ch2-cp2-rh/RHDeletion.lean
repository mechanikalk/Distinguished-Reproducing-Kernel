import RHAdjoint
import RHScalarNorm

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

/-- Given a reference a and a value b after deleting a prime, act by
    the scalar m satisfying m a = p (a-b). The action is defined on
    the whole plane. No norm or label preservation enters this graph. -/
def DeletionAction (Q : X → X → Prop) (e o p a b x y : X) : Prop :=
  ∃ d t m, IntrinsicSum Q b d a ∧ am_mul Q e o p d t ∧
    am_mul Q e o m a t ∧ am_mul Q e o m x y

theorem deletion_graph (w : rw_marked Q e o f M D P)
    (ra : Aligned Q e a) (live : ¬ SameRow Q a o) (bd : IntrinsicSum Q b d a)
    (pd : am_mul Q e o p d t) (ma : am_mul Q e o m a t) (x y : X) :
    DeletionAction Q e o p a b x y ↔ am_mul Q e o m x y := by
  constructor
  · rintro ⟨u,v,r,bu,pu,rv,xy⟩
    have vt := am_congr w pu pd am_refl ((an_group w).cancel bu bd am_refl)
    have rm := (am_cancel w live (aq_comm w rv ra) (aq_comm w ma ra)).mpr vt
    exact am_move w xy rm am_refl am_refl
  exact fun xy => ⟨d,t,m,bd,pd,ma,xy⟩

/-- Every pair of coefficients with nonzero reference determines one
    multiplier, even when it fails to preserve the tables. -/
theorem deletion_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rp : Aligned Q e p) (ra : Aligned Q e a) (rb : Aligned Q e b)
    (live : ¬ SameRow Q a o) :
    ∃ d t m, IntrinsicSum Q b d a ∧ am_mul Q e o p d t ∧ am_mul Q e o m a t ∧
      (∀ r, am_mul Q e o r a t → r=m) ∧
      (∀ x y, DeletionAction Q e o p a b x y ↔ am_mul Q e o m x y) ∧
      ∀ x, ∃ y, DeletionAction Q e o p a b x y := by
  obtain ⟨d,bd⟩ := (an_group w).reversible.onto b a
  obtain ⟨t,pd,_⟩ := am_total w rp d
  obtain ⟨m,ma⟩ := ap_divide w ra (am_closed w pd (az_diff_axis w rb ra bd)) live
  have graph := deletion_graph w ra live bd pd ma
  refine ⟨d,t,m,bd,pd,ma,fun _ r => pin (rw_exact pin (ad_axis w ma))
    ((am_cancel w live (aq_comm w r ra) (aq_comm w ma ra)).mpr am_refl),graph,?_⟩
  intro x
  obtain ⟨y,xy,_⟩ := am_total w (ad_axis w ma) x
  exact ⟨y,(graph _ _).mpr xy⟩

/-- One literal diagonal suffices on either face. The conclusion
    applies to every point, including points outside the scalar axis. -/
theorem deletion_return (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ra : Aligned Q e a) (live : ¬ SameRow Q a o) (bd : IntrinsicSum Q b d a)
    (pd : am_mul Q e o p d t) (ma : am_mul Q e o m a t) :
    ((∃ z, K a a z ∧ K t t z) ↔ NormAt Q e o m e) ∧
    ((∃ z, L a a z ∧ L t t z) ↔ NormAt Q e o m e) ∧
    (NormAt Q e o m e ↔ hs_central K (DeletionAction Q e o p a b)) ∧
    (NormAt Q e o m e ↔ hs_central L (DeletionAction Q e o p a b)) := by
  have graph := deletion_graph w ra live bd pd ma
  have act := (graph _ _).mpr ma
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have both := hs_central_both sol (DeletionAction Q e o p a b)
  obtain ⟨j,_,mj,_⟩ := am_star_total w (ad_axis w ma)
  obtain ⟨⟨u,ku,_⟩,⟨v,lv,_⟩⟩ := ac_total w a a
  have ka := (k' _ _ _).mpr ku
  have la := (l' _ _ _).mpr lv
  have ck : hs_central K (DeletionAction Q e o p a b) → ∃ z, K a a z ∧ K t t z :=
    fun h => ⟨u,ka,(h.1.compares act act u).mp ka⟩
  have cl : hs_central L (DeletionAction Q e o p a b) → ∃ z, L a a z ∧ L t t z :=
    fun h => ⟨v,la,(h.1.compares act act v).mp la⟩
  have ktest := fun h => (show NormAt Q e o m e from
    ⟨j,mj,diagonal_unit w (.inl k') live mj ma h⟩)
  have eq : NormAt Q e o m e ↔ hs_central K (DeletionAction Q e o p a b) := by
    constructor
    · rintro ⟨_,star,unit⟩
      exact hs_phase_central w k' l' star unit graph
    exact fun h => ktest (ck h)
  exact ⟨⟨ktest,fun h => ck (eq.mp h)⟩,
    ⟨fun h => ⟨j,mj,diagonal_unit w (.inr l') live mj ma h⟩,
      fun h => cl (both.mp (eq.mp h))⟩,eq,eq.trans both⟩

#print axioms deletion_graph
#print axioms deletion_total
#print axioms deletion_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
