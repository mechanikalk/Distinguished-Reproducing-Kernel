import RHGermExtract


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

/-- Construct a single pair of names for all references and starts.
    A blank first input is allowed. No decision procedure for Q
    is assumed. -/
theorem coupled_reassemble (h : (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t) :
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a) := by
  obtain ⟨⟨b,c,bc⟩,back⟩ := h
  have full := unitrow_expand back
  have sym := unitrow_reverse back.2
  obtain ⟨p,pp⟩ := recenter_mark full.2 bc
  obtain ⟨cells,fixed,quiet,order⟩ := table_recover (recenter_at full pp).1
  have old := And.intro cells (And.intro fixed quiet)
  intro e x
  have names : ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      Contact.Match Q e x v u := by
    rcases unitrow_cases (unitrow_joint.mp back) bc e with zero|⟨s,es⟩
    · exact ⟨e,e,.inl am_refl,.inl am_refl,raw_self,
        raw_transpose sym (reread_null (e:=e) (a:=x) sym zero zero).2.1⟩
    obtain ⟨a,read⟩ := table_read old es e x
    obtain ⟨u,v,eu,uv,vu⟩ := table_opposite old es read.1
    exact ⟨u,v,eu.1,uv.1,uv.2.1,raw_chain read.2.1 (raw_flip vu)⟩
  obtain ⟨u,v,eu,ev,uv,m⟩ := names
  refine ⟨u,v,eu,ev,uv,?_⟩
  intro H G pair i j ei xj k a r t
  have inv := reread_invariant.mp ((reread_transpose cells).mp order) H G pair e x i j ei xj
  have link := raw_chain (raw_flip m) inv
  constructor
  · rintro ⟨kt,ka,cmp⟩
    obtain ⟨o,d,_,blank,left,_⟩ := (full.2 r k t).mp kt
    exact ⟨o,d,k,blank,left,recenter_rev left,sym _ _ kt,
      table_transfer (table_named old kt ka) (raw_chain link cmp)⟩
  rintro ⟨_,_,_,_,left,right,tz,read⟩
  have zk := recenter_cancel full.2 (recenter_rev (recenter_join left right))
  have atK := coupled_reference zk read
  exact ⟨(zk t).mp (sym _ _ tz),atK.1,raw_chain (raw_flip link) atK.2.1⟩

theorem coupled_equiv :
    ((∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a)) ↔
    (∃ x y, Q x y) ∧
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t :=
  ⟨fun h => ⟨h.1,coupled_extract h.2⟩,fun h => ⟨h.1,coupled_reassemble h⟩⟩

theorem coupled_criterion :
    (∃ e K L, Q e e ∧ rax_solution Q e K L) ↔
    (∃ x y, Q x y) ∧
    ∀ e x, ∃ u v, Contact.A Q e u ∧ Contact.A Q e v ∧ Contact.Match Q u e e v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H e i → G x j → ∀ k a r t,
      (Q k t ∧ Contact.A Q k a ∧ Contact.Match Q i j k a ↔
        ∃ o d z, Origin Q o ∧ PairLink Q r k d o ∧ PairLink Q d o r z ∧
          Q t z ∧ RawRead Q z v u a) :=
  unitrow_unmarked.trans coupled_equiv.symm

#print axioms coupled_reassemble
#print axioms coupled_equiv
#print axioms coupled_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
