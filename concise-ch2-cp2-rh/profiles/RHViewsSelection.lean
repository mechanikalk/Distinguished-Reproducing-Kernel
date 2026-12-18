import RHViewsProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

variable {K L : X → X → X → Prop}

/-- Inverses are obtained by interchanging the two tables in
    the output match. Neither unique point names nor choice is needed. -/
theorem views_inverse (sym : ∀ a b, Q a b → Q b a) (r : SameViews Q R) :
    ∃ S, SameViews Q S ∧
      (∀ x y, ReadThrough Q R S x y ↔ Q x y) ∧
      (∀ x y, ReadThrough Q S R x y ↔ Q x y) := by
  have p := views_paired sym r
  have inv := repeat_paired.mpr (rb_shift_back (repeat_paired.mp p))
  obtain ⟨S,s,row,_⟩ := views_table sym inv
  refine ⟨S,s,?_,?_⟩
  · intro x y
    obtain ⟨i,xi⟩ := p.1.1 x
    exact (views_through s xi).trans (row i x xi y)
  intro x y
  obtain ⟨i,ix⟩ := p.1.2.1 x
  exact (views_through r (row x i ix)).trans (ix y)

/-- The value of a cell is its answer in every table with the same views. -/
theorem views_match (sym : ∀ a b, Q a b → Q b a) :
    Contact.Match Q x y u v ↔ ∀ R, SameViews Q R → (R x y ↔ R u v) := by
  constructor
  · intro h R m
    have p := views_paired sym m
    obtain ⟨i,xi⟩ := p.1.1 x
    obtain ⟨j,uj⟩ := p.1.1 u
    exact (xi y).trans ((h _ _ p i j xi uj).trans (uj v).symm)
  intro h H G p i j xi uj
  obtain ⟨R,m,row,_⟩ := views_table sym p
  exact (row x i xi y).symm.trans ((h R m).trans (row u j uj v))

theorem views_multiply (sym : ∀ a b, Q a b → Q b a) :
    (∃ H G, Contact.Paired Q H G ∧ H e u ∧ H x y) ↔
    (∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q u t) ∧ (∀ t, R x t ↔ Q y t)) := by
  constructor
  · rintro ⟨_,_,p,eu,xy⟩
    obtain ⟨R,m,row,_⟩ := views_table sym p
    exact ⟨R,m,row e u eu,row x y xy⟩
  rintro ⟨_,m,eu,xy⟩
  exact ⟨_,_,views_paired sym m,eu,xy⟩

/-- This proof of both motions does not use the converse, any
    selected kernel, or any rule for recording propositions. -/
theorem views_before_selection (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e → ∃ f, Q f f ∧
    (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
    (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
      (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
    hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
    ∀ x y, PathTurn Q f e x y ↔
      ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have ret := views_from_joint given.2.1 (fun _ R => (given.2.2 R).mp)
  have m := views_motion_laws ret
  exact ⟨m.1.mp given.1,m.2.2⟩

/-- Recover both equalities directly from a normalized solution,
    separately from the proof which starts at those equalities. -/
theorem views_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  have old := opposed_all (axisread_criterion.mp ⟨e,K,L,ee,s⟩).2
  obtain ⟨once,center⟩ := views_criterion.mpr (views_equivalent.mpr old)
  exact ⟨⟨e,e,ee⟩,once,center ⟨e,e,ee⟩⟩

theorem views_exists :
    ∃ (X : Type) (Q : X → X → Prop), (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  obtain ⟨X,Q,h,old,_⟩ := opposed_exists
  obtain ⟨once,center⟩ := views_criterion.mpr (views_equivalent.mpr old)
  exact ⟨X,Q,h,once,center h⟩

/-- One cubic selects both graphs. The formula and the input use
    only the table, its directions, its views and the joint readings. -/
theorem views_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  have old := views_forward (views_from_joint given.2.1 (fun _ R => (given.2.2 R).mp))
  have sym := (opposed_split old).1
  have link := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  obtain ⟨mark,all⟩ := opposed_select ⟨given.1,old⟩
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨⟨_,solve,observe,_⟩,_,⟨o,b,c,zero,eb,bc,powers⟩,_⟩ := all e ee
  let A₀ (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
  let M₀ (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
    ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
  let S₀ (z b a : X) := ∃ c d r, A₀ e z c ∧ M₀ c c d ∧ M₀ c d r ∧ M₀ r b a
  have sums (a x y : X) : A₀ a x y ↔ add a x y :=
    exists_congr (fun w => and_congr Iff.rfl (link w a x y).symm)
  have products (a x y : X) : M₀ a x y ↔ mul a x y :=
    or_congr Iff.rfl (views_multiply sym)
  have cubic (z b a : X) : S₀ z b a ↔ S z b a :=
    exists_congr (fun c => exists_congr (fun d => exists_congr (fun r =>
      and_congr (sums e z c) (and_congr (products c c d)
        (and_congr (products c d r) (products r b a))))))
  have cell (x y z : X) : (Contact.A Q e z ∧ Contact.Match Q y x e z) ↔ value x y z :=
    and_congr Iff.rfl (views_match sym)
  have pairs (K L : X → X → X → Prop) :
      rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b) := by
    apply (solve K L).trans
    have compact (x y a : X) :
        (∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S₀ z e a) ↔ C x y a := by
      refine exists_congr ?_
      intro z
      exact ⟨fun ⟨d,m,s⟩ => ⟨(cell x y z).mp ⟨d,m⟩,(cubic _ _ _).mp s⟩,
        fun ⟨v,s⟩ => ⟨v.1,(views_match sym).mpr v.2,(cubic _ _ _).mpr s⟩⟩
    have partner (x y b : X) :
        (∃ z t w, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q w ∧
          A₀ z t w ∧ (S₀ t b e ∨ (S₀ t e w ∧ Origin Q b))) ↔ B x y b := by
      refine exists_congr (fun z => exists_congr (fun t => exists_congr (fun w => ?_)))
      have rest := and_congr (Iff.rfl (a:=Origin Q w)) (and_congr (sums z t w)
        (or_congr (cubic t b e) (and_congr (cubic t e w) (Iff.rfl (a:=Origin Q b)))))
      exact ⟨fun ⟨d,m,r⟩ => ⟨(cell x y z).mp ⟨d,m⟩,rest.mp r⟩,
        fun ⟨v,r⟩ => ⟨v.1,(views_match sym).mpr v.2,rest.mpr r⟩⟩
    exact ⟨fun ⟨h,g⟩ => ⟨fun x y a => (h x y a).trans (compact x y a),
      fun x y a => (g x y a).trans (partner x y a)⟩,
      fun ⟨h,g⟩ => ⟨fun x y a => (h x y a).trans (compact x y a).symm,
      fun x y a => (g x y a).trans (partner x y a).symm⟩⟩
  have sol := (pairs C B).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨sol,pairs,fun K L => (observe K L).trans ((solve K L).symm.trans (pairs K L)),
    hs_group_duality sol,unitrow_readback sol ee,
    ⟨o,b,c,zero,(sums _ _ _).mp eb,(sums _ _ _).mp bc,powers⟩,
    (hs_member_rule sol _).mp ⟨views_recover sol ee,hs_member_rule sol⟩⟩

#print axioms views_inverse
#print axioms views_match
#print axioms views_multiply
#print axioms views_before_selection
#print axioms views_recover
#print axioms views_exists
#print axioms views_select
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
