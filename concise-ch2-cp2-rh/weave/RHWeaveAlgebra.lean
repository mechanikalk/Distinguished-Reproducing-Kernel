import RHWeaveProduct


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}



theorem weave_blank (za : Origin Q a) (zc : Origin Q c) : ContactPath Q e b a c :=
  ⟨fun _ => ⟨fun _ => .inr (fun ⟨j,_,cj⟩ => zc j cj),
    fun _ => .inr (fun ⟨j,_,aj⟩ => za j aj)⟩,.inl ⟨za,zc⟩⟩

theorem weave_mul_swap (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (comm : hs_pair_order Q)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b))
    (eb : Contact.A Q e b) (h : PathMul Q e a b c) : PathMul Q e b a c := by
  rcases cases b with zb|⟨j,bj⟩
  · exact .inl ⟨zb,weave_zero h zb⟩
  have hb := weave_mark flat reg ee bj eb
  refine .inr ⟨hb,?_⟩
  rcases h with ⟨za,zc⟩|⟨ha,bc⟩
  · exact weave_blank za zc
  obtain ⟨_,pa⟩ := weave_partner ee pairs ha
  obtain ⟨_,pb⟩ := weave_partner ee pairs hb
  obtain ⟨v,av⟩ := cover _ _ _ _ ee bj eb a
  have row := comm (repeat_paired.mp pb) (repeat_paired.mp pa) hb bc ha av
  exact inward_name av (am_rev row)

/-- The inverse sends each actual output back to its input, including
    inputs away from the unit direction. -/
theorem weave_mul_back (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (cases : ∀ x, Origin Q x ∨ ∃ t, Q x t)
    (cover : ∀ a b i j, Q a i → Q b j → Contact.A Q a b → ∀ x, ∃ u, ContactPath Q a b x u)
    (ee : Q e e) (comm : hs_pair_order Q)
    (pairs : ∀ k a t i, Q k t → Q a i → Contact.A Q k a →
      ∃ b, Contact.Paired Q (ContactPath Q k a) (ContactPath Q k b))
    (ea : Contact.A Q e a) (ai : Q a i) :
    ∃ b, Contact.A Q e b ∧ PathMul Q e a b e ∧ PathMul Q e b a e ∧
      ∀ x u, (PathMul Q e a x u ↔ PathMul Q e b u x) := by
  obtain ⟨b,j,eb,bj,back⟩ := weave_to_unit flat cover ee ea ai
  have ha := weave_mark flat reg ee ai ea
  have hb := weave_mark flat reg ee bj eb
  have g : PathMul Q e b a e := .inr ⟨hb,back⟩
  have f := weave_mul_swap flat reg cases cover ee comm pairs ea g
  refine ⟨b,eb,f,g,?_⟩
  rcases f with ⟨za,_⟩|⟨_,forth⟩
  · exact (za i ai).elim
  obtain ⟨_,p⟩ := weave_partner ee pairs ha
  obtain ⟨_,q⟩ := weave_partner ee pairs hb
  intro x u
  constructor
  · rintro (⟨za,_⟩|⟨_,xu⟩)
    · exact (za i ai).elim
    exact .inr ⟨hb,incidence_lift (repeat_paired.mpr (rb_shift_back (repeat_paired.mp p)))
      forth xu (weave_id cover ee u)⟩
  rintro (⟨zb,_⟩|⟨_,ux⟩)
  · exact (zb j bj).elim
  exact .inr ⟨ha,incidence_lift (repeat_paired.mpr (rb_shift_back (repeat_paired.mp q)))
    back ux (weave_id cover ee x)⟩

/-- Scalar multiplication and reversible action without square roots. -/
theorem weave_multiply (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ a x, Contact.A Q e a → ∃ u, PathMul Q e a x u) ∧
    (∀ a b x y u v, Contact.Row Q a b → Contact.Row Q x y →
      PathMul Q e a x u → PathMul Q e b y v → Contact.Row Q u v) ∧
    (∀ a x y, PathMul Q e a x y → Contact.A Q e x → Contact.A Q e y) ∧
    (∀ x, PathMul Q e e x x) ∧
    (∀ a x, Contact.A Q e a → Origin Q x → PathMul Q e a x x) ∧
    (∀ a b c, Contact.A Q e b → PathMul Q e a b c → PathMul Q e b a c) ∧
    (∀ a b c x y z, PathMul Q e a b c → PathMul Q e b x y → PathMul Q e a y z →
      PathMul Q e c x z) ∧
    ∀ a i, Contact.A Q e a → Q a i → ∃ b, Contact.A Q e b ∧
      PathMul Q e a b e ∧ PathMul Q e b a e ∧ ∀ x u,
      (PathMul Q e a x u ↔ PathMul Q e b u x) := by
  obtain ⟨ee,comm,all,pairs⟩ := weave_recover h
  obtain ⟨split,sym,point,resolve,carry,via,eq,law⟩ := h
  obtain ⟨_,_,_,_,_,cover⟩ := pivot_recover (Q := Q) (e := e)
    ⟨split,sym,point,resolve,carry,weave_old via,eq,law⟩
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have cases := reach_cases point resolve
  have id := weave_id cover ee
  refine ⟨?_,fun _ _ _ _ _ _ => weave_congr ee all,fun _ _ _ => weave_close,
    fun x => .inr ⟨id e,id x⟩,?_,fun _ _ _ => weave_mul_swap flat reg cases cover ee comm pairs,
    fun _ _ _ _ _ _ => weave_assoc ee id pairs,
    fun _ _ => weave_mul_back flat reg cases cover ee comm pairs⟩
  · intro a x ea
    rcases cases a with z|⟨i,ai⟩
    · exact ⟨a,.inl ⟨z,z⟩⟩
    obtain ⟨u,xu⟩ := cover _ _ _ _ ee ai ea x
    exact ⟨u,.inr ⟨weave_mark flat reg ee ai ea,xu⟩⟩
  intro a x ea zx
  rcases cases a with z|⟨i,ai⟩
  · exact .inl ⟨z,zx⟩
  exact .inr ⟨weave_mark flat reg ee ai ea,weave_blank zx zx⟩

/-- The bare middle point is exactly surjectivity of the square map
    on the unit direction. No square-root function is chosen. -/
theorem weave_roots (h : (∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t) ∧
    (∀ x y, Q x y → Q y x) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) ∧
    (∀ x y t s, Q x t → Q y s → (¬ ∃ i, Q x i ∧ Q y i) →
      ∃ r, Q y r ∧ ∀ l, Contact.A Q l t → Contact.A Q l r) ∧
    (∀ a b x u w y v z, Contact.A Q e a → Contact.A Q e b →
      ContactPath Q e a x u → ContactPath Q e b u e →
      ContactPath Q e b x w → ContactPath Q e a y v → ContactPath Q y v w z → Q z e) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y) ∧
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → (CrossReading Q e f k u b v ↔ CrossReading Q e f d e z v)) :
    (∀ y s, Q y s → (¬ ∃ i, Q e i ∧ Q y i) →
      ∃ a, ContactPath Q a e y a) ↔ (∀ y, Contact.A Q e y → ∃ a, PathMul Q e a a y) := by
  have ee := (weave_recover h).1
  obtain ⟨split,sym,point,resolve,carry,via,eq,law⟩ := h
  obtain ⟨_,_,_,_,_,cover⟩ := pivot_recover (Q := Q) (e := e)
    ⟨split,sym,point,resolve,carry,weave_old via,eq,law⟩
  have flat := pivot_flat sym carry
  have reg := pivot_transfer carry
  have cases := reach_cases point resolve
  have id := weave_id cover ee
  constructor
  · intro step y ey
    rcases cases y with z|⟨s,ys⟩
    · exact ⟨y,.inl ⟨z,z⟩⟩
    rcases ey with row|off
    · exact ⟨e,.inr ⟨id e,inward_name (id e) (am_rev row)⟩⟩
    obtain ⟨a,ya⟩ := step y s ys off
    have ea := (ya.1 e).mp (.inr off)
    obtain ⟨i,ai⟩ := single_live ya ys
    exact ⟨a,.inr ⟨weave_mark flat reg ee ai ea,weave_transpose ya⟩⟩
  intro root y s ys off
  obtain ⟨a,p⟩ := root y (.inr off)
  rcases p with ⟨_,zy⟩|⟨_,ay⟩
  · exact (zy s ys).elim
  exact ⟨a,weave_transpose ay⟩

#print axioms weave_blank
#print axioms weave_mul_swap
#print axioms weave_mul_back
#print axioms weave_multiply
#print axioms weave_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
