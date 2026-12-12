import NativeLocalQuotient
import NativeLocalSingle
import NativeLocalTable

/-! The interpreted statements speak only about incidence, the
three marks and the drawing tests. No entry asserts a chart, a
relabeling to a candidate space, or truth of an older book. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeClosureProof
variable {X : Type} {Q : X → X → Prop} {e f i : X} {V : Interpretation}

def meaning (Q : X → X → Prop) (e f i : X) : Interpretation
  | 0 => RowSeparation Q
  | 1 => LeanPencils Q e f
  | 2 => Transversal Q e f
  | 3 => Rise Q e f
  | 4 => Shear Q e f
  | 5 => Reflection Q e f i
  | 6 => Projection Q e f
  | 7 => SparseTests Q e f i
  | 8 => Rays Q e f
  | 9 => LeanDrawings Q e f i
  | 10 => UnitSteps Q e f
  | 11 => ClusterTests Q e f i
  | 12 => IntegerSteps Q e f
  | 13 => PointTests Q e f i
  | 14 => ¬ Box Q
  | 15 => Fork Q
  | 16 => PointGround Q e f i
  | _ => False

def Repairs (Q : X → X → Prop) (e f i : X) :=
  LocalCheck.Single rules (meaning Q e f i)

def Full (V : Interpretation) := ∀ n, V n ↔ n<17

/-- Even constructively, a failure of separation would exhibit a fork.
No decision on the existence of an edge is needed. -/
theorem force_separation (h : Fork Q → RowSeparation Q) : RowSeparation Q := by
  intro x y hxy same hx
  obtain ⟨z,hz⟩ := hx
  exact h ⟨x,y,z,hxy,hz,(same z).mp hz⟩ x y hxy same ⟨z,hz⟩

theorem equation_full : Equation (meaning Q e f i) ↔ Full (meaning Q e f i) := by
  refine ⟨fun h => ?_,fun g => (nonempty_iff.mpr g).1⟩
  have a := equation_iff.mp h
  exact nonempty_iff.mp ⟨h,0,force_separation (Q:=Q) (fun t =>
    (a 0).mpr ⟨((a 15).mp t).1,by decide⟩)⟩

theorem certified_iff : Models V rules ∧ LocalCheck.Delete rules V ↔ Equation V := by
  refine ⟨fun h => TransferBook.recoverable_support ((LocalCheck.delete_iff h.1 proper).mp h.2),?_⟩
  intro h
  have s := TransferBook.support_recoverable proper h
  exact ⟨s.1,(LocalCheck.delete_iff s.1 proper).mpr s⟩

private theorem index (r : Rule) (hr : r ∈ rules) : LocalCheck.fetch rules r.2=some r := by
  unfold rules at hr
  repeat' (cases hr <;> first | rfl | rename_i hr)

private theorem requires (h : LocalCheck.Supported rules V) (n : Nat) (xs : List Nat)
    (tab : LocalCheck.fetch rules n=some (xs,n)) (hn : V n) : Holds V xs := by
  obtain ⟨r,hr,rfl,hp⟩ := h n hn
  have same := Option.some.inj (tab.symm.trans (index r hr))
  have eq : r.1=xs := congrArg Prod.fst same.symm
  exact eq ▸ hp

/-- The backward rules force all tested premises. No forward rule
validity is assumed. Address 15 is reconstructed geometrically. -/
theorem repairs_full : Repairs Q e f i ↔ Full (meaning Q e f i) := by
  apply (LocalCheck.single_iff proper).trans
  constructor
  · intro h
    have take := requires h
    have top (hx : meaning Q e f i 0) := take 0 [16] rfl hx 16 (.head _)
    have split (hx : meaning Q e f i 16) := take 16 [1,9,10,13,14] rfl hx
    have firsts (hx : meaning Q e f i 16) :=
      take 14 [0,1,2,3,4,5,6,7] rfl (split hx 14 (LocalCheck.present_iff.mp rfl))
    have sep : RowSeparation Q := force_separation (fun ht => by
      have p := take 15 [1,2,3,4,5] rfl ht 1 (.head _)
      exact firsts (take 1 [16] rfl p 16 (.head _)) 0 (.head _))
    have last := top sep
    have b := firsts last
    have t := split last
    have ray := take 9 [1,2,3,4,5,8] rfl (t 9 (LocalCheck.present_iff.mp rfl)) 8 (LocalCheck.present_iff.mp rfl)
    have limits := take 13 [1,9,11,12] rfl (t 13 (LocalCheck.present_iff.mp rfl))
    have m : PencilMoves Q e f :=
      ⟨b 1 (LocalCheck.present_iff.mp rfl),b 2 (LocalCheck.present_iff.mp rfl),b 3 (LocalCheck.present_iff.mp rfl),b 4 (LocalCheck.present_iff.mp rfl)⟩
    have fork := m.fork (i:=i) (b 5 (LocalCheck.present_iff.mp rfl))
    intro n
    refine ⟨fun hn => ?_,fun hn => ?_⟩
    · obtain ⟨r,hr,rfl,_⟩ := h n hn
      exact head_lt r hr
    · repeat' first
        | exact False.elim (Nat.not_lt_zero n hn)
        | (rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he|_
           · subst n
             first | exact last | exact fork | exact ray | exact t _ (LocalCheck.present_iff.mp rfl)
                   | exact limits _ (LocalCheck.present_iff.mp rfl) | exact b _ (LocalCheck.present_iff.mp rfl)
           clear hn; rename_i hn)
  · intro h n hn
    exact (equation_full.mpr h n).mp hn

theorem repairs_equation : Repairs Q e f i ↔ Equation (meaning Q e f i) :=
  repairs_full.trans equation_full.symm

theorem Repairs.ground (h : Repairs Q e f i) : LocalGround Q e f i := by
  have g := repairs_full.mp h
  exact ⟨(g 0).mpr (by decide),⟨(g 1).mpr (by decide),(g 2).mpr (by decide),
    (g 3).mpr (by decide),(g 4).mpr (by decide)⟩,(g 5).mpr (by decide),
    (g 6).mpr (by decide),(g 7).mpr (by decide)⟩

theorem Repairs.integer_language (h : Repairs Q e f i) :
    IntegerSteps Q e f ∧ CodeAgreement Q e f := by
  have steps : IntegerSteps Q e f := (repairs_full.mp h 12).mpr (by decide)
  exact ⟨steps,steps.code_arithmetic⟩

#print axioms meaning
#print axioms Repairs
#print axioms force_separation
#print axioms equation_full
#print axioms certified_iff
#print axioms repairs_full
#print axioms repairs_equation
#print axioms Repairs.ground
#print axioms Repairs.integer_language
end Concise.NativeIncidenceDiagram.LocalBook
