import InternalDomain

/-! A moving presentation and the internally typed return, with actual feedback.
The list is used only to look up a unique site. The returned tables, masses
and composition are computed without any call on an inadmissible operand. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram.SymmetryTest
namespace Joint
variable {X : Type} {H : Kernel X} {xs : List X} {j : X → X}

def destination (xs : List X) (T : Kernel X) (x : X) :=
  (xs.find? (fun y => decide (T x y < 0))).getD x

theorem destination_eq (enum : Enumeration xs) (move : ∀ x y, H x y < 0 ↔ y = j x)
    (x : X) : destination xs H x = j x := by
  unfold destination
  cases eq : xs.find? (fun y => decide (H x y < 0)) with
  | none =>
    exact False.elim ((List.find?_eq_none.mp eq (j x) (enum.full _))
      (decide_eq_true ((move _ _).mpr rfl)))
  | some y =>
    have hy := List.find?_some eq
    exact (move x y).mp (of_decide_eq_true hy)

abbrev World (H : Kernel X) := Internal H × (X → X)

def advance (xs : List X) (v : World H) : World H :=
  (internalStep v.1,fun x => destination xs v.1.k.val (v.2 x))

def history (xs : List X) (p : Internal H) : Nat → World H
  | 0 => (p,id)
  | n+1 => advance xs (history xs p n)

structure AtStep (xs : List X) (p : Internal H) (v : World H) : Prop where
  actual : v.1 = p
  stored : v.1.k.val = H
  perm : Perm v.2
  readout : pull v.2 H = v.1.k.val
  regenerated : Generated (pull v.2 H) = Generated H
  same : (advance xs v).1 = v.1
  change : (advance xs v).2 ≠ v.2
  back : advance xs (advance xs v) = v

theorem recursive_return {p : Internal H} (fix : internalStep p = p) (pk : p.k.val = H)
    (enum : Enumeration xs) (move : ∀ x y, H x y < 0 ↔ y = j x)
    (inv : ∀ x, j (j x) = x) (sym : Preserves H j) (nontrivial : ∃ x, j x ≠ x)
    (n : Nat) : AtStep xs p (history xs p n) := by
  have next (u : X → X) : advance xs (p,u) = (p,fun x => j (u x)) := by
    change (internalStep p,fun x => destination xs p.k.val (u x)) = _
    simp only [fix,pk,destination_eq enum move]
  have reach (k : Nat) : ∃ u, Perm u ∧ Preserves H u ∧ history xs p k = (p,u) := by
    induction k with
    | zero => exact ⟨id,perm_of_twice (fun _ => rfl),fun _ _ => rfl,rfl⟩
    | succ k ih =>
      obtain ⟨u,b,h,eq⟩ := ih
      have pj := perm_of_twice inv
      refine ⟨fun x => j (u x),⟨fun he => b.inj (pj.inj he),?_⟩,
        fun x y => (sym _ _).trans (h x y),(congrArg (advance xs) eq).trans (next _)⟩
      intro y
      obtain ⟨x,hx⟩ := b.onto (j y)
      exact ⟨x,(congrArg j hx).trans (inv _)⟩
  obtain ⟨u,b,h,eq⟩ := reach n
  have read : pull u H = H := funext fun x => funext fun y => h x y
  rw [eq]
  refine ⟨rfl,pk,b,read.trans pk.symm,congrArg Generated read,?_,?_,?_⟩
  · rw [next]
  · rw [next]
    intro he
    obtain ⟨y,ne⟩ := nontrivial
    obtain ⟨x,rfl⟩ := b.onto y
    exact ne (congrFun he x)
  · simp only [next,inv]

#print axioms destination_eq
#print axioms recursive_return
end Joint

open Joint
namespace Six
theorem internal_history (n : Nat) : AtStep sites inside (history sites inside n) :=
  recursive_return all_internal.1 rfl enumeration generated turn_twice datum.returns datum.moves n

/-- The moving presentations in the earlier event and the restricted event agree. -/
theorem same_presentation (n : Nat) :
    (history sites inside n).2 = (run (recover id,id) n).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ret := (internal_history n).stored
    have orig := (every_step start n).2.1.trans (recovered start)
    funext x
    change destination sites (history sites inside n).1.k.val ((history sites inside n).2 x) =
      (run (recover id,id) n).2 (seek (run (recover id,id) n).1.k x)
    rw [ret,orig,destination_eq enumeration generated,ih]
    have admissible := (every_step start n).1
    exact (natural _ admissible.2 x).trans (congrArg _ (lookup x).symm)

#print axioms internal_history
#print axioms same_presentation
end Six

namespace BoolTest.Eight
theorem internal_history (n : Nat) :
    AtStep sites inside (history sites inside n) ∧
    Generated (history sites inside n).1.k.val Z ∧
    ¬ Second Q e f i := by
  have ret : AtStep sites inside (history sites inside n) :=
    recursive_return (exact_internal (extends_joint passes) mass_inside) rfl
      passes.sites generated datum.twice datum.returns datum.moves n
  exact ⟨ret,ret.stored.symm ▸ indicator_inside,fails_second⟩

#print axioms internal_history
end BoolTest.Eight
end Concise.NativeIncidenceDiagram.SymmetryTest
