import BranchSupportPrefix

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

/-- A subfamily indexed by the same count represents every table
    of the larger family up to agreement. Test one member against
    the target, then delete it from both families on a miss. -/
theorem branch_full_subset (w : rw_marked Q e o f M D P) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let indexed := fun d (F : (X → X → Prop) → Prop) =>
      ∃ I : X → (X → X → Prop) → Prop,
        (∀ i, rc_count Q e o i → ro_less Q e o i d → ∃ U, I i U) ∧
        (∀ U, F U ↔ ∃ i, I i U) ∧
        ∀ i U, I i U → rc_count Q e o i ∧ ro_less Q e o i d ∧
          ∀ j V, I j V → (SameRow Q i j ↔ equal U V)
    ∀ b, rc_count Q e o b → ∀ H G, indexed b H → indexed b G →
      (∀ U, H U → G U) → (∀ T U, G T → G U → equal T U ∨ ¬ equal T U) →
      ∀ T, G T → ∃ U, H U ∧ equal U T := by
  intro equal indexed b hb
  refine rc_induct hb (fun i => ∀ j l, SameRow Q i j → SameRow Q i l →
    ∀ H G, indexed j H → indexed l G →
      (∀ U, H U → G U) → (∀ T U, G T → G U → equal T U ∨ ¬ equal T U) →
      ∀ T, G T → ∃ U, H U ∧ equal U T) ?_ ?_ b b am_refl am_refl
  · intro i io j l _ il H G _ g _ _ T t
    obtain ⟨I,_,onto,faith⟩ := g
    obtain ⟨k,h⟩ := (onto T).mp t
    obtain ⟨hk,lt,_⟩ := faith k T h
    exact (branch_lower w (rc_null am_refl) hk
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) k).1
      (ro_lt_rows w lt am_refl (am_trans (am_rev il) io))).elim
  intro i k hi prev step j l kj kl H G h g sub test T t
  have member : ∃ A, H A := by
    obtain ⟨I,full,onto,_⟩ := h
    obtain ⟨A,a⟩ := full i hi (ro_lt_rows w (roc_next w step) am_refl kj)
    exact ⟨A,(onto A).mpr ⟨i,a⟩⟩
  obtain ⟨A,a⟩ := member
  rcases test A T (sub A a) t with yes|no
  · exact ⟨A,a,yes⟩
  have hk := rc_succ hi step
  obtain ⟨p,_,pj,small⟩ := branch_delete w j (branch_count_row w hk kj) H h A a
  obtain ⟨q,_,ql,large⟩ := branch_delete w l (branch_count_row w hk kl) G g A (sub A a)
  obtain ⟨U,u,eq⟩ := prev p q (rc_injective w step pj kj) (rc_injective w step ql kl)
    (fun V => H V ∧ ¬ equal A V) (fun V => G V ∧ ¬ equal A V) small large
    (fun V v => ⟨sub V v.1,v.2⟩) (fun V W v z => test V W v.1 z.1) T ⟨t,no⟩
  exact ⟨U,u.1,eq⟩

#print axioms branch_full_subset
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
