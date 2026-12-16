import RowMeaning

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Drk.Logicality.NativeArithmetic
open Concise.ConstructiveScope

variable {X : Type} {Q R M D P : X → X → Prop}
variable {e o f x y z : X} {K L : X → X → X → Prop}

/-- On the generated domain, y lies above x when some count increments x to y. -/
def sr_below (R : X → X → Prop) (e o x y : X) :=
  ∃ z, rc_count R e o z ∧ IntrinsicSum R x z y

theorem sr_le (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {m n : Nat} (a : rnum_at Q e o m x) (b : rnum_at Q e o n y) :
    sr_below R e o x y ↔ m ≤ n := by
  constructor
  · rintro ⟨z,c,s⟩
    obtain ⟨k,h⟩ := rnum_cover ((sr_count d e o z).mp c)
    have eq := rnum_faithful w (rnum_add w a h ((d.2 x z y).mp s)) b am_refl
    exact eq ▸ Nat.le_add_right m k
  intro h
  have gap : ∃ k, m + k = n := by
    clear b
    change Nat.le m n at h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | step _ ih =>
      obtain ⟨k,hk⟩ := ih
      exact ⟨k.succ,congrArg Nat.succ hk⟩
  obtain ⟨k,hk⟩ := gap
  obtain ⟨z,p⟩ := rnum_total w k
  exact ⟨z,(sr_count d e o z).mpr (rnum_count p),
    (d.2 x z y).mpr ((rnum_add_iff w a p).mpr (hk.symm ▸ b))⟩

/-- Use a single register to pass a generated row into the finite test. -/
def sr_test (R : X → X → Prop) (e o : X) (i : Nat) (ψ : NFormula) (x : X) :=
  sr_formula R e o (Function.update (fun _ _ => False) i (fun y => SameRow R y x)) ψ

/-- A failed test advances by the unit. A successful test returns the
    least successful row. No proof, numerical valuation, or bound on
    the number of steps occurs in this relation. -/
def sr_step (R : X → X → Prop) (e o : X) (U : X → Prop) (x y : X) :=
  rc_count R e o x ∧
    ((¬ U x ∧ IntrinsicSum R x e y) ∨
     (U x ∧ rc_count R e o y ∧ U y ∧ ∀ z, rc_count R e o z → U z → sr_below R e o y z))

/-- An earlier finite formula construction leaves only one register free.
    The very same syntax runs on every agreeing presentation. -/
theorem sr_compile_test (w : rw_marked Q e o f M D P) (φ : NFormula)
    (hs : Supported φ) (hc : formulaRegisters φ = []) :
    ∃ i ψ, scFin_Row ψ ∧ formulaRegisters (.existsReg i ψ) = [] ∧
      ∀ R, sr_agree R Q → ∀ n x, rnum_at Q e o n x →
        (sr_test R e o i ψ x ↔ scThreshold (fun _ => 0) φ n = true) := by
  obtain ⟨i,ψ,fin,closed,run⟩ := scFin_compile hs hc
  refine ⟨i,ψ,fin,closed,?_⟩
  intro R d n x v
  let zero : Nat → Nat := fun _ => 0
  have env : sr_environment Q e o (fun _ _ => False) zero (formulaRegisters (.existsReg i ψ)) := by
    rw [closed]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have read := sr_meaning w d ψ (sr_assign (i := i) (regs := formulaRegisters ψ) w d env v)
  exact read.trans ((scFin_eval_iff fin _).symm.trans
    ((run zero n).trans (scFin_eval_iff (scFin_cut_row hs n) zero).symm))

/-- The row transition represents the numerical return at every input.
    In the positive case minimality is proved using a numerical witness
    already at that input. -/
theorem sr_turn (w : rw_marked Q e o f M D P) (d : sr_agree R Q)
    {φ : NFormula} (hs : Supported φ) {U : X → Prop}
    (run : ∀ n x, rnum_at Q e o n x → (U x ↔ scThreshold (fun _ => 0) φ n = true))
    {n : Nat} (v : rnum_at Q e o n x) (y : X) :
    sr_step R e o U x y ↔ rnum_at Q e o (scTurn (scThreshold (fun _ => 0) φ) n) y := by
  let b := scThreshold (fun _ => 0) φ
  have cx := (sr_count d e o x).mpr (rnum_count v)
  have inc : IntrinsicSum R x e y ↔ rnum_at Q e o n.succ y :=
    (d.2 x e y).trans (rnum_add_iff w v (rnum_one w))
  rcases scTurn_cases b n with ⟨shift,ahead⟩|⟨le,least⟩
  · have no : ¬ U x := fun t => Nat.not_succ_le_self n (ahead n ((run n x v).mp t))
    change sr_step R e o U x y ↔ rnum_at Q e o (scTurn b n) y
    rw [shift]
    constructor
    · rintro ⟨_,⟨_,s⟩|⟨yes,_⟩⟩
      · exact inc.mp s
      exact False.elim (no yes)
    exact fun p => ⟨cx,.inl ⟨no,inc.mpr p⟩⟩
  have yes : U x := (run n x v).mpr (scThreshold_grows _ _ hs le least.1)
  constructor
  · rintro ⟨_,⟨no,_⟩|⟨_,cy,ty,minimum⟩⟩
    · exact False.elim (no yes)
    obtain ⟨m,a⟩ := rnum_cover ((sr_count d e o y).mp cy)
    have first : scLeast b m := by
      refine ⟨(run m y a).mp ty,?_⟩
      intro k t
      obtain ⟨z,h⟩ := rnum_total w k
      exact (sr_le w d a h).mp (minimum z ((sr_count d e o z).mpr (rnum_count h))
        ((run k z h).mpr t))
    exact (scLeast_unique first least) ▸ a
  intro a
  refine ⟨cx,.inr ⟨yes,(sr_count d e o y).mpr (rnum_count a),
    (run _ y a).mpr least.1,?_⟩⟩
  intro z c t
  obtain ⟨k,h⟩ := rnum_cover ((sr_count d e o z).mp c)
  exact (sr_le w d a h).mpr (least.2 k ((run k z h).mp t))

#print axioms sr_below
#print axioms sr_le
#print axioms sr_test
#print axioms sr_step
#print axioms sr_compile_test
#print axioms sr_turn
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
