namespace Concise.Tagged
open LogicalStrength HelperLogic
universe u v w

/-- Two tests of a proposition. Logical consequence observes the
    first coordinate. The equality test compares both coordinates. -/
def same (p q : Prop × Prop) := (p.1 ↔ q.1) ∧ (p.2 ↔ q.2)
def atom (P : Prop) := (P,P)
def both (p q : Prop × Prop) := (p.1 ∧ q.1,p.2 ∧ q.2)
def either (p q : Prop × Prop) := (p.1 ∨ q.1,p.2 ∨ q.2)
def arr (p q : Prop × Prop) := (p.1 → q.1,p.1 → q.2)
def opposite (p : Prop × Prop) := arr p (atom False)
def every {α : Sort u} (p : α → Prop × Prop) := (∀ i, (p i).1,∀ i, (p i).2)

theorem same_atom (P Q : Prop) : same (atom P) (atom Q) ↔ (P ↔ Q) :=
  ⟨fun h => h.1,fun h => ⟨h,h⟩⟩

theorem closed_both (P Q : Prop) : same (both (atom P) (atom Q)) (atom (P ∧ Q)) :=
  ⟨Iff.rfl,Iff.rfl⟩
theorem closed_either (P Q : Prop) : same (either (atom P) (atom Q)) (atom (P ∨ Q)) :=
  ⟨Iff.rfl,Iff.rfl⟩
theorem closed_arr (P Q : Prop) : same (arr (atom P) (atom Q)) (atom (P → Q)) :=
  ⟨Iff.rfl,Iff.rfl⟩
theorem closed_every {α : Sort u} (P : α → Prop) :
    same (every (fun i => atom (P i))) (atom (∀ i, P i)) :=
  ⟨Iff.rfl,Iff.rfl⟩

/-- The five schemes with variable propositions allow unrestricted
    pairs. They are tested for arbitrary values in both coordinates. -/
def unrestricted : Prop :=
  (∀ (b : Prop × Prop) (α : Sort u) [Nonempty α], same (every (fun _ : α => b)) b) ∧
  (∀ p q, same (opposite (either p q)) (both (opposite p) (opposite q))) ∧
  (∀ (n : Nat) (P : Fin (n+1) → Prop × Prop),
    same (every P) (both (P 0) (every (fun i : Fin n => P i.succ)))) ∧
  (∀ (α : Sort u) (p q : α → Prop × Prop) (b : α),
    same (every (fun a => arr (either (atom (a=b)) (q a)) (p a)))
      (both (p b) (every (fun a => arr (q a) (p a))))) ∧
  (∀ a b c, same (both (both a b) c) (both a (both b c)))

theorem unrestricted_valid : unrestricted.{u} := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro b α h
    exact ⟨@logic15 b.1 α h,@logic15 b.2 α h⟩
  · intro p q
    exact ⟨@logic19 p.1 q.1,@logic19 p.1 q.1⟩
  · intro n P
    exact ⟨@logic24 n (fun i => (P i).1),@logic24 n (fun i => (P i).2)⟩
  · intro α p q b
    exact ⟨@logic27 α (fun i => (p i).1) (fun i => (q i).1) b,
      @logic27 α (fun i => (p i).2) (fun i => (q i).1) b⟩
  intro a b c
  exact ⟨@logic28 a.1 b.1 c.1,@logic28 a.2 b.2 c.2⟩

theorem distinct :
    ∃ p q : Prop × Prop, (p.1 ↔ q.1) ∧ same (opposite p) (opposite q) ∧ ¬same p q :=
  ⟨(True,True),(True,False),Iff.rfl,⟨Iff.rfl,Iff.rfl⟩,fun e => e.2.mp True.intro⟩

/- The other 31 terminal equations have no free proposition or
   predicate variables. Lift each side diagonally, retaining its
   complete quantified telescope. -/
open Lean Elab Term in
private def translateAtoms : Lean.Expr → Lean.Expr
  | .forallE x t b info => .forallE x t (translateAtoms b) info
  | e => mkApp2 (mkConst ``same) (mkApp (mkConst ``atom) e.appFn!.appArg!)
      (mkApp (mkConst ``atom) e.appArg!)

open Lean Elab Term in
elab "tagged% " n:ident : term => do
  let info ← getConstInfo (← realizeGlobalConstNoOverloadWithInfo n)
  let some value := info.value? true | throwError "missing statement"
  let levels := if info.levelParams.length == 2 then [Level.succ .zero,Level.succ (.param `u)]
    else [Level.param `u]
  return translateAtoms (value.instantiateLevelParams info.levelParams (levels.take info.levelParams.length))

def diagonal : Prop :=
  (tagged% raw01) ∧ (tagged% raw02) ∧ (tagged% raw03) ∧ (tagged% raw04) ∧ (tagged% raw05) ∧ (tagged% raw06) ∧
  (tagged% raw07) ∧ (tagged% raw08) ∧ (tagged% raw09) ∧ (tagged% raw10) ∧ (tagged% raw11) ∧ (tagged% raw12) ∧
  (tagged% raw13) ∧ (tagged% raw14) ∧ (tagged% raw16) ∧ (tagged% raw17) ∧ (tagged% raw18) ∧ (tagged% raw20) ∧
  (tagged% raw21) ∧ (tagged% raw22) ∧ (tagged% raw23) ∧ (tagged% raw25) ∧ (tagged% raw26) ∧ (tagged% raw29) ∧
  (tagged% raw30) ∧ (tagged% raw31) ∧ (tagged% raw32) ∧ (tagged% raw33) ∧ (tagged% raw34) ∧ (tagged% raw35) ∧
  (tagged% raw36)

theorem diagonal_exact : diagonal.{u} ↔ nine.{u} := by
  constructor
  · intro t
    have f : pending047.{1,u+1} := by
      intro α β a b
      exact (@t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 α β a b).1
    have v : pending092.{u} := by
      intro α n z x y
      exact (@t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 α n z x y).1
    have d : pending120.{u} := by
      intro G g a b
      exact (@t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 G g a b).1
    exact ⟨f,v,v,v,v,v,v,v,d⟩
  rintro ⟨f,v,_,_,_,_,_,_,d⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic01 x0 x1 x2 x3)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic02 x0 x1 x2 x3)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic03 x0 x1 x2 x3)
  · intro x0 x1 x2 x3 x4 x5 x6 x7
    exact (same_atom _ _).mpr (@logic04 x0 x1 x2 x3 x4 x5 x6 x7)
  · intro x0 x1 x2 x3 x4 x5
    exact (same_atom _ _).mpr (@logic05 x0 x1 x2 x3 x4 x5)
  · intro x0 x1 x2 x3 x4
    exact (same_atom _ _).mpr (@logic06 x0 x1 x2 x3 x4)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic07 x0 x1 x2 x3)
  · intro x0 x1 x2 x3 x4
    exact (same_atom _ _).mpr (@logic08 x0 x1 x2 x3 x4)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic09 x0 x1 x2 x3)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic10 x0 x1 x2 x3)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic11 x0 x1 x2 x3)
  · intro x0 x1
    exact (same_atom _ _).mpr (@logic12 x0 x1)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic13 x0 x1 x2 x3)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic14 x0 x1 x2 x3)
  · intro x0 x1 x2
    exact (same_atom _ _).mpr (@logic16 x0 x1 x2)
  · intro x0 x1 x2
    exact (same_atom _ _).mpr (@logic17 x0 x1 x2)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic18 x0 x1 x2 x3)
  · intro x0 x1
    exact (same_atom _ _).mpr (@logic20 x0 x1)
  · intro x0 x1
    exact (same_atom _ _).mpr (@logic21 x0 x1)
  · intro x0 x1 x2
    exact (same_atom _ _).mpr (@logic22 x0 x1 x2)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@f x0 x1 x2 x3)
  · intro x0 x1 x2
    exact (same_atom _ _).mpr (@logic25 x0 x1 x2)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic26 x0 x1 x2 x3)
  · intro x0 x1 x2
    exact (same_atom _ _).mpr (@logic29 x0 x1 x2)
  · intro x0 x1
    exact (same_atom _ _).mpr (@logic30 x0 x1)
  · intro x0 x1 x2 x3 x4
    exact (same_atom _ _).mpr (@logic31 x0 x1 x2 x3 x4)
  · intro x0 x1
    exact (same_atom _ _).mpr (@logic32 x0 x1)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic33 x0 x1 x2 x3)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@logic34 x0 x1 x2 x3)
  · intro x0 x1 x2 x3 x4
    exact (same_atom _ _).mpr (@v x0 x1 x2 x3 x4)
  · intro x0 x1 x2 x3
    exact (same_atom _ _).mpr (@d x0 x1 x2 x3)

theorem algebra_exact :
    unrestricted.{u} ∧ diagonal.{u} ∧
      (∃ p q : Prop × Prop, (p.1 ↔ q.1) ∧ same (opposite p) (opposite q) ∧ ¬same p q)
    ↔ pointwise.{1,u+1} ∧ splitEq.{u} := by
  apply Iff.trans _ nine_exact
  exact ⟨fun h => diagonal_exact.mp h.2.1,fun h => ⟨unrestricted_valid,diagonal_exact.mpr h,distinct⟩⟩
end Concise.Tagged
