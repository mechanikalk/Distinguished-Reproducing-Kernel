import RHAxisReadClosure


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

/-- Vary the endpoint test arbitrarily. Exactly the following
    conditions survive. This does not use the specific cycle test. -/
theorem axisread_minimum :
    (∃ R : X → X → Prop, ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x) ↔
    (∀ k t, Q k t → Q t k) ∧
    (∀ x k t, Q k t → ∃ o d, Origin Q o ∧ PairLink Q x k d o) ∧
    ∀ x k z, PairLink Q x k x z → Contact.Row Q k z := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨sym,ret⟩ := unitrow_reverse_iff.mp (axisread_reverse h)
    exact ⟨sym,recenter_split.mp ret⟩
  rintro ⟨sym,links,unique⟩
  refine ⟨fun _ _ => True,?_⟩
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,zero,l⟩ := links x k t kt
    exact ⟨o,d,k,zero,l,recenter_rev l,sym k t kt,True.intro⟩
  rintro ⟨_,_,z,_,l,r,tz,_⟩
  exact (unique x k z (recenter_join l r) t).mpr (sym _ _ tz)

/-- The last joint projection already witnesses a live direction
    of agreement. No arithmetic or path comparison is used. -/
theorem axisread_direction (h : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o x k ∧ ThreeProjections Q d o x z ∧ Q t z ∧
      R z x) (kt : Q k t) (x : X) :
    ∃ f i j, Q f i ∧ ¬ Q f j ∧ Contact.Agree Q f x k := by
  obtain ⟨_,_,_,_,_,⟨_,_,_,_,_,_,⟨e,f,i,_,_,fi,off,_,same,_⟩⟩,_⟩ := (h x k t).mp kt
  exact ⟨f,i,e,fi,off e (.inl am_refl),same⟩

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)
open Double

/-- Even replacing the endpoint test by an arbitrary relation
    cannot repair a projection that identifies distinct rows. -/
theorem axisread_four :
    let Q := Double.rel (F:=Complex)
    let e := e4 (F:=Complex)
    let z : Vec Complex := (pe,pe)
    Q e e ∧ Origin Q zero4 ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ A B, Contact.Paired Q A B → ∀ x y u v, A x u → B y v → h4 x y = h4 u v) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n) ∧
    JointProjection Q e z e e ∧ ¬ Contact.Row Q e z ∧
    ¬ ∃ R : Vec Complex → Vec Complex → Prop, ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧ R z x := by
  obtain ⟨ee,zero,point,exactly,turns,_,_,_,diff,edge,_⟩ := pointlaw_four
  exact ⟨ee,zero,point,exactly,turns,edge,diff,
    fun ⟨_,h⟩ => diff (am_rev (axisread_row h (pointlaw_edge edge)))⟩

#print axioms axisread_minimum
#print axioms axisread_direction
#print axioms axisread_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
