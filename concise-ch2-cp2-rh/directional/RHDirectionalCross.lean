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
variable {x y u v i j k z o e f a b c d p q r s t w : X}


/-- Expand the two evaluations at an arbitrary test. Only columns
    of the reference direction have to agree. -/
theorem directional_expand (sym : ∀ x y, Q x y → Q y x) (m : SameViews Q T)
    (read : ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
      (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    let H (z i : X) := ∀ a, T z a ↔ Q i a
    ∀ A B, Contact.Paired Q A B → ∀ j b c d, A x j → H e b → A b c → H c d →
      ∀ a, Contact.A Q e a → (Q j a ↔ Q d a) := by
  intro H A B p j b c d xj eb bc cd a ea
  obtain ⟨S,s,row,_⟩ := views_table sym p
  have left := views_through (y:=a) (views_product sym s m) eb
  have right := views_through (y:=a) m (row b c bc)
  exact (row x j xj a).symm.trans
    ((read S s a ea).trans (left.trans (right.trans (cd a))))

/-- Rearrange an arbitrary pair using three instances of the same
    comparison. The first changes are inverse, inverse followed by B,
    and B. This forces the uniform crossing without assuming it. -/
theorem directional_cross (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (m : Contact.Paired Q H G) (test : ∀ A B, Contact.Paired Q A B → ∀ j b c d, A x j → H e b → A b c → H c d →
      ∀ a, Contact.A Q e a → (Q j a ↔ Q d a)) :
    ∀ A B, Contact.Paired Q A B → ∀ i j u v, A e i → B x j → G i u → G u v → Q v j := by
  intro A B p i j u v ei xj iu uv
  have inv := repeat_paired.mpr (rb_shift_back (repeat_paired.mp m))
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  have both := repeat_paired.mpr (sc_join (repeat_paired.mp inv) (repeat_paired.mp swap))
  obtain ⟨h,eh⟩ := m.1.1 e
  obtain ⟨r,rx⟩ := m.1.2.1 x
  obtain ⟨b,eb⟩ := p.2.1.1 e
  obtain ⟨c,bc⟩ := m.1.1 b
  obtain ⟨n,rn⟩ := p.2.1.1 r
  obtain ⟨w,wu⟩ := p.1.2.1 u
  obtain ⟨l,hl⟩ := p.2.1.1 h
  obtain ⟨d,ld⟩ := m.1.1 l
  have eu := (m.2.1.2.2 iu e).mp ((p.1.2.2 ei e).mp (.inl (fun _ => Iff.rfl)))
  have ev := (m.2.1.2.2 uv e).mp eu
  have ew := (p.1.2.2 wu e).mpr eu
  have cu := (m.2.2 bc iu).mp ((swap.2.2 eb ei).mp ee)
  have nu := (test _ _ both n h b c ⟨r,rx,rn⟩ eh ⟨e,eh,eb⟩ bc u eu).mpr cu
  have rw := (swap.2.2 rn wu).mpr nu
  have hw := (test _ _ inv r h e h rx eh eh eh w ew).mp rw
  have dv := (m.2.2 ld uv).mp ((swap.2.2 hl wu).mp hw)
  exact sym _ _ ((test _ _ swap j h l d xj eh hl ld v ev).mpr dv)

/-- Reproduction on the diagonal supplies the two cases of every
    unit reading. The zero case is tested only with the identity. -/
theorem directional_units (sym : ∀ x y, Q x y → Q y x) (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j := by
  intro e x ee
  obtain ⟨T,m|zero,test⟩ := read e x ee
  · have p := views_paired sym m
    exact .inr ⟨_,_,repeat_paired.mpr (sc_swap sym (repeat_paired.mp p)),
      directional_cross sym ee p (directional_expand sym m test)⟩
  refine .inl ?_
  intro a ea xa
  obtain ⟨i,_,j,_,ja⟩ := (test Q (views_self Q) a ea).mp xa
  exact zero j a ja

#print axioms directional_expand
#print axioms directional_cross
#print axioms directional_units
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
