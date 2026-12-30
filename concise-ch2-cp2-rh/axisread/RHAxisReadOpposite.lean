import RHAxisReadRead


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

/-- A test carrying k to i and detecting u there gives an actual
    image of k at u. Its partner carries k to a row with the same
    contact as u. -/
theorem axisread_image (sym : ∀ x y, Q x y → Q y x)
    (kk : Q k k) (read : RawRead Q k k u u) :
    Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u := by
  rcases read.2.2 with zero|⟨_,_,i,p,ki,iu⟩
  · exact .inl zero
  obtain ⟨a,ka⟩ := p.2.1.1 k
  have au := (p.2.1.2.2 ka u).mp (local_incidence read.1)
  have row := ge_touch (frame_direction.mp au) (sym _ _ iu) (sym _ _ ((p.2.2 ki ka).mp kk))
  exact .inr ⟨_,_,reread_names (repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))),a,ka,am_rev row⟩

/-- Pull back k along the partner. This produces an aligned opposite
    for every aligned name. -/
theorem axisread_opposite (sym : ∀ x y, Q x y → Q y x)
    (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u)
    (kk : Q k k) (hit : Origin Q u ∨ ∃ H G, Contact.Paired Q H G ∧ H k u) :
    ∃ b, Contact.A Q k b ∧ Contact.Match Q u k k b := by
  rcases hit with zero|⟨_,_,p,ku⟩
  · exact ⟨u,.inr (fun ⟨t,_,ut⟩ => zero t ut),
      raw_chain (raw_transpose sym (reread_null (a:=k) (e:=u) sym zero zero).2.1)
        (reread_null (a:=u) (e:=k) sym zero zero).2.1⟩
  obtain ⟨b,bk⟩ := p.2.1.2.1 k
  exact ⟨b,(p.2.1.2.2 bk k).mpr (.inl am_refl),raw_flip (axisread_preserve cyc kk p ku bk)⟩

/-- An arbitrary opposite v can now be replaced by the aligned b
    simultaneously in all paired tests. This is equality of readings.
    There is no claim that v itself must lie on the axis. -/
theorem axisread_replace (sym : ∀ x y, Q x y → Q y x)
    (own : ∀ k x, Q k k → Contact.A Q k x → RawRead Q k k x x)
    (cyc : ∀ k x, Q k k → ∃ u v, Contact.A Q k u ∧ Contact.Match Q u k k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j v u) (kk : Q k k) (x : X) :
    ∃ u b, RawRead Q k k u u ∧ RawRead Q k u k b ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j, H k i → G x j → Contact.Match Q i j b u := by
  obtain ⟨u,v,ku,uv,all⟩ := cyc k x kk
  have read := own k u kk ku
  have hit := axisread_image sym kk read
  obtain ⟨b,kb,ub⟩ := axisread_opposite sym cyc kk hit
  have change := raw_transpose sym (contactlaw_transport sym hit (raw_chain (raw_flip uv) ub))
  exact ⟨u,b,read,table_transfer (own k b kk kb) ub,
    fun H G p i j ki xj => raw_chain (all H G p i j ki xj) change⟩

theorem axisread_extract (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Q z z → (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u)) :
    (∀ k x, Q k k →
      ∃ u v, RawRead Q k k u u ∧ RawRead Q k u k v ∧
      ∀ H G, Contact.Paired Q H G → ∀ i j a, H k i → G x j →
        ((Contact.A Q k a ∧ Contact.Match Q i j k a) ↔ RawRead Q k v u a)) ∧
    ∀ x y t, Q t y ↔ ∃ o a z, Origin Q o ∧
      PairLink Q x y a o ∧ PairLink Q a o x z ∧ Q z t := by
  have ret := axisread_reverse (R:=fun z x => Q z z →
      (Contact.A Q z x → Origin Q x ∨ ∃ H G i, Contact.Paired Q H G ∧ H z i ∧ Q i x) ∧
      ∃ u v, Contact.A Q z u ∧ Contact.Match Q u z z v ∧
        ∀ H G, Contact.Paired Q H G → ∀ i j, H z i → G x j → Contact.Match Q i j v u) h
  have own := axisread_own h
  refine ⟨?_,ret⟩
  intro k x kk
  obtain ⟨u,b,left,right,all⟩ :=
    axisread_replace (unitrow_reverse ret) own (axisread_cycle h) kk x
  refine ⟨u,b,left,right,?_⟩
  intro H G p i j a ki xj
  have m := all H G p i j ki xj
  exact ⟨fun ans => table_transfer (own k a kk ans.1) (raw_chain (raw_flip m) ans.2),
    fun ans => ⟨ans.1,raw_chain m ans.2.1⟩⟩

#print axioms axisread_image
#print axioms axisread_opposite
#print axioms axisread_replace
#print axioms axisread_extract
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
