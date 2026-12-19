import BranchWitnessReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}
variable {Y Z C E : X → X → Prop}

/-- Inclusion preserves the order of the recovered counts. Remove
    the same table from both families at each successor, allowing
    the predecessor to have any name of its row. -/
theorem branch_size_mono (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ d m, rc_count Q e o d → rc_count Q e o m →
      ∀ F G, indexed d F → indexed m G → (∀ U, F U → G U) → ¬ ro_less Q e o m d := by
  intro equal indexed d m hd hm
  refine rc_induct hd (fun i => ∀ j l, SameRow Q i j → rc_count Q e o l →
    ∀ F G, indexed j F → indexed l G → (∀ U, F U → G U) → ¬ ro_less Q e o l j)
    ?_ ?_ d m am_refl hm
  · intro i io j l ij hl _ _ _ _ _ lt
    exact branch_lower w (rc_null am_refl) hl
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) l).1
      (ro_lt_rows w lt am_refl (am_trans (am_rev ij) io))
  intro i k hi prev step j l kj hl F G f g sub lt
  have hj := branch_count_row w (rc_succ hi step) kj
  have member : ∃ A, F A := by
    obtain ⟨I,full,onto,_⟩ := f
    obtain ⟨A,a⟩ := full i hi (ro_lt_rows w (roc_next w step) am_refl kj)
    exact ⟨A,(onto A).mpr ⟨i,a⟩⟩
  obtain ⟨A,a⟩ := member
  obtain ⟨p,hp,pj,small⟩ := branch_delete w j hj F f A a
  obtain ⟨q,hq,ql,large⟩ := branch_delete w l hl G g A (sub A a)
  have bound := prev p q (rc_injective w step pj kj) hq _ _ small large
    (fun U u => ⟨sub U u.1,u.2⟩)
  rcases branch_cut_successor w hp pj hl lt with low|same
  · exact bound (ro_trans w (roc_next w ql) low)
  exact bound (ro_lt_rows w (roc_next w ql) am_refl same)

#print axioms branch_size_mono
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
