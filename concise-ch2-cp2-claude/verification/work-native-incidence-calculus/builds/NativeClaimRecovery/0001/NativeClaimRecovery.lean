import NativePresentationControl
import NativeGeometricFixedClaims

/-! A stronger support test. Remove each true claim in turn and require
a checked derivation from other true claims. This property is invariant
under changes of presentation that preserve the models. -/
set_option genInjectivity false
set_option maxHeartbeats 2300000
namespace Concise.NativeClaimRecovery
open NativeClosureProof NativeIncidenceClaims
open NativeSelection (Vec)
open NativeRelationSelection (Relation Stable)
variable {m : Nat} {T U : Table} {V : Interpretation}

def Recoverable (T : Table) (V : Interpretation) : Prop :=
  Models V T ∧ ∀ i, V i → ∃ xs, i ∉ xs ∧ Holds V xs ∧ Entails T (xs,[i])

theorem invariant (h : ∀ W, Models W T ↔ Models W U) (V : Interpretation) :
    Recoverable T V ↔ Recoverable U V := by
  simp only [Recoverable,Entails,h]

theorem checked_iff (T : Table) (V : Interpretation) :
    Recoverable T V ↔ Models V T ∧ ∀ i, V i →
      ∃ xs, i ∉ xs ∧ Holds V xs ∧ check T (xs,[i]) (saturate T xs).2=true := by
  unfold Recoverable
  have he (xs : List Nat) (i : Nat) :
      check T (xs,[i]) (saturate T xs).2=true ↔ Entails T (xs,[i]) :=
    check_saturated_iff T (xs,[i])
  simp only [he]

/-- If no applicable rule can supply i, deleting i preserves the model.
The reduced model contradicts entailment from the remaining true claims. -/
theorem supported (h : Recoverable T V) : Exact T V := by
  refine ⟨h.1,fun i hi => ?_⟩
  obtain ⟨xs,hn,hx,he⟩ := h.2 i hi
  apply Classical.byContradiction
  intro no
  let W : Interpretation := fun j => V j ∧ j≠i
  have hm : Models W T := by
    intro r hr hw
    have ha : Holds V r.1 := fun j hj => (hw j hj).1
    exact ⟨h.1 r hr ha,fun hri => no ⟨r,hr,hri,ha⟩⟩
  have hxs : Holds W xs := fun j hj => ⟨hx j hj,fun e => hn (e ▸ hj)⟩
  exact (he W hm hxs i (by simp)).2 rfl

theorem proper (r : Rule) (hr : r ∈ theory) : r.2 ∉ r.1 := by
  have h : theory.all (fun r => decide (r.2 ∉ r.1))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h _ hr)

theorem exact_iff_recoverable (V : Interpretation) :
    Exact theory V ↔ Recoverable theory V := by
  refine ⟨fun h => ⟨h.1,fun i hi => ?_⟩,supported⟩
  obtain ⟨r,hr,rfl,hx⟩ := h.2 i hi
  refine ⟨r.1,proper _ hr,hx,?_⟩
  intro W hw hp j hj
  obtain rfl := List.mem_singleton.mp hj
  exact hw _ hr hp

theorem geometric_iff (u v : Vec m) (P : Relation m) :
    Recoverable theory (holds u v P) ↔ Stable u v P :=
  (exact_iff_recoverable _).symm.trans (exact_iff _ _ _)

theorem enlarged_iff (u v : Vec m) (P : Relation m) :
    Recoverable enlarged (holds u v P) ↔ Stable u v P :=
  (invariant enlarged_models _).trans (geometric_iff _ _ _)

theorem restored_exclusion :
    ¬ Recoverable enlarged (holds (NativeSelection.zeroVec 0) (NativeSelection.zeroVec 0)
      NativeRelationSelection.orthogonal) := by
  intro h
  exact presentation_control.2 (supported ((invariant enlarged_models _).mp h))

def without (i : Fin 30) := (List.range 30).filter (fun j => decide (j≠i.val))

theorem without_iff (i : Fin 30) (j : Nat) : j ∈ without i ↔ j<30 ∧ j≠i.val := by
  simp [without]

theorem excluded (i : Fin 30) : i.val ∉ without i :=
  fun h => ((without_iff _ _).mp h).2 rfl

def trial (i : Fin 30) : Question := (without i,List.range 30)
def derivation (i : Fin 30) := (saturate theory (without i)).2

theorem restores (i : Fin 30) : complete theory (trial i) (derivation i)=true := by
  have he : Entails theory (trial i) := by
    intro W hw hx j hj
    have hn := List.mem_range.mp hj
    by_cases ht : j=i.val
    · obtain ⟨r,hr,hj',hb⟩ := producers j hn
      have hp : Holds W r.1 := by
        intro k hk
        exact hx k ((without_iff _ _).mpr ⟨hb _ hk,fun he =>
          proper r hr ((show k=r.2 from he.trans (hj'.trans ht).symm) ▸ hk)⟩)
      rw [← hj']
      exact hw _ hr hp
    · exact hx _ ((without_iff _ _).mpr ⟨hn,ht⟩)
  have hs : check theory (trial i) (derivation i)=true := (check_saturated_iff _ _).mpr he
  have hsub : includes (List.range 30) (without i)=true :=
    (includes_iff _ _).mpr fun j hj => List.mem_range.mpr ((without_iff i j).mp hj).1
  exact (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hs,hsub⟩,
    show closed theory (List.range 30)=true by decide⟩

theorem empty_fails (i : Fin 30) (p : Proof) : check theory ([],[i.val]) p=false := by
  apply impossible (xs:=[]) (by decide) (by decide)
  rfl

end Concise.NativeClaimRecovery
