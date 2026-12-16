import SignedTurnColumn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

open Concise.ContactInput (edgeReturn)

/-- The contact relation itself returns. The proposed table passes
    the symmetry and diagonal tests but fails the full response law. -/
def hs_reproduction_gap (K U : X → X → X → Prop) :=
  hs_same_tests K U ∧ edgeReturn (Links U) ∧
    (∀ x y z, hs_dual U x y z ↔ hs_mate U x y z) ∧
    (∀ x y z, hs_resolve U x y z ↔ U x y z) ∧ ¬ hs_face U ∧
    ¬ ∃ e o f M D P Z, rw_marked (Links U) e o f M D P ∧
      rpb_test (Links U) o Z ∧ hs_either (Links U) e o Z U

theorem hs_gap_of (k : hs_face K) (s : hs_same_tests K U) (bad : ¬ hs_face U) :
    hs_reproduction_gap K U := by
  obtain ⟨g,d,r⟩ := hs_survives k s
  exact ⟨s,g,d,r,bad,hs_response_excluded k s bad⟩

/-- A selective reversal. No field, supplied quarter turn or
    classification of symmetric spaces occurs among the inputs. -/
theorem hs_selective_return (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ U i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧
      am_star Q e o i j ∧ am_mul Q e o i j e ∧
      hs_reproduction_gap K U ∧ hs_reproduction_gap L (hs_dual U) ∧
      hs_pattern Q K U ∧ hs_pattern Q L (hs_dual U) ∧
      (∀ x y z, hs_dual (hs_dual U) x y z ↔ U x y z) ∧
      hs_turn_column Q e o i j K ∧ ¬ hs_turn_column Q e o i j U ∧
      (∀ V, hs_same_tests K V → hs_pattern Q K V →
        (∀ x z, V x e z → K x e z ∨ K e x z) →
        (hs_face V ↔ hs_turn_column Q e o i j V)) ∧
      (∀ x y z, U x y z ↔ hs_reorder (fun t => SameRow Q t i ∨ SameRow Q t j) K x y z) ∧
      (∀ x y z, hs_dual U x y z ↔ hs_reorder (fun t => SameRow Q t i ∨ SameRow Q t j) L x y z) ∧
      (∀ x y z, am_star Q e o z z →
        (U x y z ↔ K x y z) ∧ (hs_dual U x y z ↔ L x y z)) ∧
      (∃ x y, Aligned Q e x ∧ IntrinsicSum Q x y o ∧ K x e j ∧ L y e i ∧
        ¬ U x e j ∧ ¬ hs_dual U y e i) ∧
      (∃ a r, Aligned Q e a ∧ K a e r ∧ U a e r ∧ ¬ K e a r) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,inj,unit,_,ne,star,opp,_,_,ji,_⟩ := an_quarter w en
  let B := fun z => SameRow Q z i ∨ SameRow Q z j
  let U := hs_reorder B K
  have eq : ∀ x y z, U x y z ↔ hs_reorder B K x y z := fun _ _ _ => Iff.rfl
  obtain ⟨pick,real,inv,rows,adj⟩ := hs_turn_labels w (B := B) star unit ne (fun _ => Iff.rfl)
  obtain ⟨same,other,step,back⟩ := hs_reorder_return w first second pick real inv eq
  have pat := hs_reorder_pattern w (.inl first) pick eq rows adj
  have pat' := hs_reorder_pattern w (.inr second) pick step rows adj
  obtain ⟨x,y,rx,xy,k,l⟩ := hs_turn_entry w first second ii inj ji
  have bj : B j := .inr am_refl
  have bi : B i := .inl am_refl
  have miss : ¬ U x e j := fun h =>
    real (hs_output_star w (.inl first) k ((hs_reorder_at eq bj).mp h)) bj
  have gap : ¬ hs_dual U y e i := fun h =>
    real (hs_output_star w (.inr second) l ((hs_reorder_at step bi).mp h)) bi
  have bad : ¬ hs_face U := fun h =>
    miss (((hs_column_valid w first second same pat).mp h x j rx).mp k)
  have bad' : ¬ hs_face (hs_dual U) := fun h =>
    gap ((hs_tests_unique (hs_face_of sol).2 h other y e i).mp l)
  obtain ⟨a,r,ra,ar,change,ri,rj⟩ := hs_untouched_skew w first en ii inj opp star unit ne
  have intact : U a e r := (hs_reorder_off eq (show ¬ B r from fun b => b.elim ri rj)).mpr ar
  have std := hs_compact_turn w first ii inj
  have criterion := hs_turn_selects w first second star unit ne std
  have alt (x z) (h : U x e z) : K x e z ∨ K e x z :=
    ((eq x e z).mp h).elim (fun b => .inr b.2) (fun b => .inl b.2)
  have fail : ¬ hs_turn_column Q e o i j U := fun law =>
    bad ((criterion U same pat alt).mpr law)
  exact ⟨U,i,j,ne,opp,star,unit,hs_gap_of (hs_face_of sol).1 same bad,
    hs_gap_of (hs_face_of sol).2 other bad',pat,pat',back,std,fail,criterion,eq,step,
    fun _ _ _ hz => ⟨hs_reorder_off eq (real hz),hs_reorder_off step (real hz)⟩,
    ⟨x,y,rx,xy,k,l,miss,gap⟩,⟨a,r,ra,ar,intact,change⟩⟩

#print axioms hs_reproduction_gap
#print axioms hs_gap_of
#print axioms hs_selective_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
