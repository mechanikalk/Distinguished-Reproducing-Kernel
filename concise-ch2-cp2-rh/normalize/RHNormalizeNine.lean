import RHNormalizeGrid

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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}

open Nine

/-- Agreement in a point's own direction separates it from
    both the blank and its opposite. -/
theorem normalize_nine_point (k x : Nine.Pt) :
    Contact.Row (Links (table true)) x k ↔
      Contact.A (Links (table true)) k x ∧ E true k x k := by
  refine ⟨fun r => ⟨.inl r,fun t _ => r t⟩,?_⟩
  rintro ⟨along,same⟩
  have eq := read_dot same
  have z : ¬ k = O → dot k k ≠ .z := fun nk h => nk ((Nine.anisotropic k).mp h)
  rcases Decidable.em (k=O) with h|nk
  · subst k
    exact fun t => same t (.inr (fun ⟨i,oi,_⟩ => nine_origin true i oi))
  rcases nine_along nk along with h|h|h
  · subst x
    exact (z nk (eq.symm.trans (dot_comm k O))).elim
  · subst x
    exact fun _ => Iff.rfl
  subst x
  have bad : neg (dot k k) = dot k k := (dot_scale k .m k).symm.trans eq
  have only (v : F) : neg v = v ↔ v = .z := by
    cases v <;> decide
  exact (z nk ((only _).mp bad)).elim

/-- The turn is skew-adjoint and its square self-adjoint for the
    same pairing. The square is different from the identity at I. -/
theorem normalize_adjoint :
    (∀ x y, dot (turn x) y = neg (dot x (turn y))) ∧
    (∀ x y, dot (turn (turn x)) y = dot x (turn (turn y))) ∧
    turn (turn I) ≠ I := by
  have skew (x y : Nine.Pt) : dot (turn x) y = neg (dot x (turn y)) := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have back (a : F) : neg (neg a) = a := by cases a <;> rfl
  refine ⟨skew,?_,(nine_turn true).2.2.2 I (by decide) |>.2.1⟩
  intro x y
  exact (skew (turn x) y).trans ((congrArg neg (skew x (turn y))).trans (back _))

/-- Both finite tables reproduce their entries, and the exact
    four-cycle, point law and all three local tests hold together.
    The normalization rule fails. -/
theorem normalize_nine :
    let Q := Links (table true)
    (∀ x y, Q x y → Q y x) ∧ Q I I ∧ Q J J ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ x, ∃ u v, LocalStep Q I J x u ∧ PathTurn Q J I x v) ∧
    (∀ k x a u v, Q k I → Contact.A Q I a → Contact.Agree Q k x a →
      LocalStep Q I J x u → LocalStep Q I J a v → Contact.Agree Q k u v) ∧
    (∀ s, KeepsLabels (table s) (fun x y => turn x = y) ∧
      (∀ x y z, RecoverFirst (table s) x y z ↔ table false x y z) ∧
      ∀ x y z, RecoverSecond (table s) x y z ↔ table true x y z) ∧
    (∀ x, dot x x = F.z ↔ x = O) ∧ (∀ x, dot x (turn x) = F.z) ∧
    (∀ x y, dot (turn x) (turn y) = dot x y) ∧
    (∀ x y, dot (turn x) y = neg (dot x (turn y))) ∧
    (∀ x y, dot (turn (turn x)) y = dot x (turn (turn y))) ∧
    (∀ x, turn (turn (turn (turn x))) = x) ∧
    (∀ x, x ≠ O → turn x ≠ x ∧ turn (turn x) ≠ x ∧ turn (turn (turn x)) ≠ x) ∧
    ¬ Normalizes Q ∧ (¬ ∃ i K L, rax_solution Q i K L) ∧ ¬ Concise.ContactInput.datum Q := by
  intro Q
  refine ⟨fun _ _ => nine_swap,nine_faces.2.2.2,nine_link.mpr rfl,cancel_fixed normalize_nine_point,
    fun x => ⟨_,_,(normalize_translate x _).mpr rfl,normalize_quarter x⟩,?_,
    fun s => ⟨(nine_turn s).2.1,nine_exact s⟩,nine_metric.1,nine_metric.2.1,nine_metric.2.2,
    normalize_adjoint.1,normalize_adjoint.2.1,(nine_turn true).2.2.1,(nine_turn true).2.2.2,
    normalize_miss,?_,nine_no_datum true⟩
  · intro k x a u v ki _ same xu av
    have nk : k ≠ O := fun h => nine_origin true I (h ▸ ki)
    apply (nine_read nk).mpr
    rw [(normalize_translate x u).mp xu,(normalize_translate a v).mp av,
      dot_add,dot_add,read_dot same]
  rintro ⟨i,K,L,h⟩
  obtain ⟨o,f,M,D,P,w,_⟩ := au_criterion.mp (rax_solution_iff.mp h)
  exact nine_excluded true i ⟨o,f,M,D,P,w⟩

#print axioms normalize_nine_point
#print axioms normalize_adjoint
#print axioms normalize_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
