import SignedExactActions

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- Exactly the exchange clauses except for a named point outside
    the reference line. All tests still quantify over the given state. -/
def hs_exact_local (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ Origin Q o ∧
  (∃ x y, Aligned Q x y ∧ Q x y) ∧
  (∀ x, Q x e → ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a) ∧
  (∀ a, Aligned Q e a → Origin Q a ∨ ∃ H J u, pmv_pair Q H J ∧ H e u ∧ H u a) ∧
  (∀ H J A B, pmv_pair Q H J → pmv_pair Q A B → ∀ x u y v z, (x=e ∨ x=o) →
    H x u → A u y → A x v → H v z → z=y) ∧
  ∃ G, hs_col_action Q G ∧ G o e

theorem hs_exact_local_iff :
    hs_exact_exchange Q e o ↔ hs_exact_local Q e o ∧ ∃ b, ¬ Aligned Q e b := by
  apply hs_exact_exchange_parts.trans
  constructor
  · rintro ⟨sym,zero,ax,off,turn,root,swap,move⟩
    exact ⟨⟨sym,zero,ax,turn,root,swap,move⟩,off⟩
  rintro ⟨⟨sym,zero,ax,turn,root,swap,move⟩,off⟩
  exact ⟨sym,zero,ax,off,turn,root,swap,move⟩

/-- The reference cannot be universal even before a transverse
    point has been constructed. The two movement tests also recover
    the product and all its inverse relations on the entire state. -/
theorem hs_exact_local_base (s : hs_exact_local Q e o) :
    (∀ y, (∀ k, Aligned Q k y) ↔ y=o) ∧ (¬ ∀ y, Aligned Q e y) ∧
    (∀ {a}, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a) ∧
    (∀ a b, Aligned Q e a → Aligned Q e b → ∃ c, Aligned Q e c ∧
      (∀ z, am_mul Q e o a b z ↔ z=c) ∧ (∀ z, am_mul Q e o b a z ↔ z=c)) ∧
    ∀ a, Aligned Q e a → a ≠ o → ∃ b, Aligned Q e b ∧ b ≠ o ∧
      (∀ t, am_mul Q e o a t e ↔ t=b) ∧ (∀ t, am_mul Q e o t a e ↔ t=b) ∧
      ∀ x y, am_mul Q e o a x y ↔ am_mul Q e o b y x := by
  obtain ⟨sym,zero,⟨x,y,_,xy⟩,_,root,swap,_⟩ := s
  have access : ∀ a, Aligned Q e a → SameRow Q o a ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
    intro a ea
    rcases root a ea with blank|⟨H,J,u,p,eu,ua⟩
    · exact .inl (hs_shift_blank zero blank)
    exact .inr ⟨_,_,pmv_join p p,u,eu,ua⟩
  have pin := (hs_axis_product_laws zero access swap).1
  have off : ¬ ∀ y, Aligned Q e y := fun all =>
    zero y (((hs_axis_direction zero pin access).mp all x) ▸ xy)
  exact ⟨pin,off,fun {_} => access _,(hs_axis_product_iff zero).mp ⟨access,swap⟩,
    (hs_exact_action_algebra sym zero off (fun {_} => access _) swap).2.2.2⟩

/-- At a fixed point the outside test is decidable. Pull it back
    through the motion carrying o to e. A preimage has the blank
    profile precisely when it is the blank itself. -/
theorem hs_exact_local_decide (s : hs_exact_local Q e o) (x : X) :
    Aligned Q e x ∨ ¬ Aligned Q e x := by
  obtain ⟨pin,off,_,_,_⟩ := hs_exact_local_base s
  obtain ⟨_,zero,_,_,root,swap,G,g,oe⟩ := s
  have fan (u : X) : hs_col Q e e u := by
    obtain ⟨v,vu⟩ := g.2.1 u
    exact (g.2.2 oe oe vu).mp ((hs_col_pivot zero).mpr (hs_col_blank zero v))
  have decide (b : X) : b=o ∨ b ≠ o := by
    rcases hs_col_read.mp (fan b) with ⟨_,eb,_⟩|⟨t,_,_,bt⟩
    · rcases root b eb with blank|⟨H,J,u,h,eu,ub⟩
      · exact .inl ((pin b).mp (hs_axis_zero blank))
      refine .inr (fun bo => off (fun y => total_aligned_flip ?_))
      exact (h.1.2.2 eu y).mpr ((h.1.2.2 ub y).mpr ((pin b).mpr bo y))
    exact .inr (fun bo => zero t (bo ▸ bt))
  rcases hs_col_read.mp (fan x) with ⟨_,ex,_⟩|⟨t,et,_,xt⟩
  · exact .inl ex
  obtain ⟨b,bx⟩ := g.2.1 x
  rcases decide b with bo|ne
  · subst b
    obtain ⟨v,vo⟩ := g.2.1 o
    have col := (g.2.2 vo oe bx).mp
      (hs_col_read.mpr (.inl ⟨hs_axis_zero zero v,hs_axis_zero zero v,am_unit⟩))
    exact .inl ((hs_col_pivot zero).mp col)
  right
  intro ex
  have eq : x=e := (hs_exact_exchange_joint zero root swap).1 (.inl rfl) (am_rev (ge_touch ex et xt))
  subst x
  apply ne
  apply (pin b).mp
  intro k
  obtain ⟨a,ka⟩ := g.1 k
  exact total_aligned_flip ((hs_col_pivot zero).mp ((g.2.2 oe bx ka).mpr (fan a)))

/-- The weaker test suffices to refute any proposed impossibility
    of full recovery on the same carrier, relation and reference. -/
theorem hs_exact_local_possible (s : hs_exact_local Q e o) :
    ¬ ¬ hs_exact_exchange Q e o := by
  intro no
  apply (hs_exact_local_base s).2.1
  intro x
  exact (hs_exact_local_decide s x).resolve_right (fun miss =>
    no (hs_exact_local_iff.mpr ⟨s,x,miss⟩))

#print axioms hs_exact_local
#print axioms hs_exact_local_iff
#print axioms hs_exact_local_base
#print axioms hs_exact_local_decide
#print axioms hs_exact_local_possible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
