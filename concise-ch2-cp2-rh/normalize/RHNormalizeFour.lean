import RHNormalizeDense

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

/-- The full unmarked rule and the local step, even with forward
    agreement, do not force a perpendicular output at every row. -/
theorem normalize_four :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e f o d : Bool × Bool),
    (∀ x y, Q x y → Q y x) ∧ Q e e ∧ Normalizes Q ∧ Q f f ∧ Origin Q o ∧
    (∀ x k, PointReturn (PointReturn Q) x k ↔ PointReturn Q x k) ∧
    (∀ x, ∃ u, LocalStep Q e f x u) ∧
    (∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) ∧
    PathTurn Q f e e f ∧ PathTurn Q f e f e ∧ PathTurn Q f e o o ∧
    (∀ x, x = o ∨ x = e ∨ x = f ∨ x = d) ∧
    (¬ ∃ u, PathTurn Q f e d u) ∧ (¬ ∃ i K L, rax_solution Q i K L) ∧
    ¬ Concise.ContactInput.datum Q := by
  obtain ⟨Q,e,f,o,d,sym,ee,ff,z,de,df,_,_,_,point,_,tot,ax,ef,fe,oo,all,miss,no,bad⟩ := shared_four
  have dd : Q d d := by
    have away (x : Bool × Bool) (dx : Q d x) : ∃ t, Q d t ∧ Q x t := by
      rcases all x with rfl|rfl|rfl|rfl
      · exact (z _ (sym _ _ dx)).elim
      · exact ⟨_,de,ee⟩
      · exact ⟨_,df,ff⟩
      exact ⟨_,de,de⟩
    have center : ∀ t, Contact.A Q d t → Q d t → Q d d := by
      intro t dt h
      rcases dt with r|sep
      · exact (r d).mp (sym _ _ h)
      exact (sep (away _ h)).elim
    obtain ⟨u,dstep⟩ := tot d
    obtain ⟨a,ae,af,_,b,c,w,i,eb,db,fc,bc,we,cw,ei,iw,ui⟩ := dstep
    have ne : ¬ Q e f := fe.1 f (.inl (fun _ => Iff.rfl))
    have ad : a = d := by
      rcases all a with rfl|rfl|rfl|h
      · exact (z _ ae).elim
      · exact (ne af).elim
      · exact (ne (sym _ _ ae)).elim
      exact h
    subst a
    have be := (db e (.inl (fun _ => Iff.rfl))).mp de
    have row := ge_touch (frame_direction.mp eb) ee be
    have cd := (bc d (.inl (fun _ => Iff.rfl))).mp ((row d).mp (sym _ _ de))
    have cf := ge_touch (frame_direction.mp fc) (sym _ _ df) cd
    have wf := (cw f (.inl (fun _ => Iff.rfl))).mp ((cf f).mp ff)
    have wd : w = d := by
      rcases all w with rfl|rfl|rfl|h
      · exact (z _ we).elim
      · exact (ne wf).elim
      · exact (ne (sym _ _ we)).elim
      exact h
    subst w
    rcases all i with h|h|h|h <;> subst i
    · have imp : ¬ Q d d := fun h => z d ((iw d (.inl (fun _ => Iff.rfl))).mpr h)
      have row' := (point d o).mpr ⟨.inr (fun ⟨t,_,ot⟩ => z t ot),fun t wt =>
        ⟨fun h => (z _ h).elim,fun h => (imp (center _ wt h)).elim⟩⟩
      exact (z _ ((row' e).mpr de)).elim
    · exact (iw d (.inl (fun _ => Iff.rfl))).mp (sym _ _ de)
    · exact (ne ((ge_touch (frame_direction.mp ei) (sym _ _ de) (sym _ _ df) f).mpr ff)).elim
    exact (iw d (.inl (fun _ => Iff.rfl))).mp ((ge_touch (frame_direction.mp ei) ee de d).mp (sym _ _ de))
  have split (x : Bool × Bool) : Origin Q x ∨ Q x x := by
    rcases all x with rfl|rfl|rfl|rfl
    · exact .inl z
    · exact .inr ee
    · exact .inr ff
    exact .inr dd
  have hit (x y : Bool × Bool) (h : Q x y) : Q x d := by
    rcases all x with rfl|rfl|rfl|rfl
    · exact (z _ h).elim
    · exact sym _ _ de
    · exact sym _ _ df
    exact dd
  have p := normalize_dense sym (fun x y i j a b => ⟨d,hit x i a,hit y j b⟩) split
  exact ⟨Q,e,f,o,d,sym,ee,p,ff,z,normalize_fixed sym p,tot,ax,ef,fe,oo,all,miss,no,bad⟩

#print axioms normalize_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
