import RHPointLawSeparation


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
open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Concise.FieldModel.Euclid (Complex)
open Double

/-- In four coordinates a single joint projection collapses a
    distinguishable pair. This pinpoints the violated return test
    before the construction of any displacement or solution. -/
theorem pointlaw_four :
    let Q := Double.rel (F:=Complex)
    let e := e4 (F:=Complex)
    let f := f4 (F:=Complex)
    let z : Vec Complex := (pe,pe)
    Q e e ∧ Origin Q zero4 ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ A B, Contact.Paired Q A B → ∀ x y u v, A x u → B y v → h4 x y = h4 u v) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧ ¬ Contact.Row Q e n) ∧
    hs_perp_motion Q (fun x y => y = turn x) ∧
    Contact.Agree Q e e z ∧ Contact.Agree Q f e z ∧ ¬ Contact.Row Q e z ∧
    JointProjection Q e z e e ∧ ¬ (∀ r k t x, Q k t ↔ ∃ o d z a u, Origin Q o ∧
      (∀ i j b c, JointProjection Q i j b c →
        (ThreeProjections Q d o i j ↔ ThreeProjections Q d o b c)) ∧
      ThreeProjections Q d o r k ∧ ThreeProjections Q d o r z ∧ Q t z ∧
      (∀ i, Contact.A Q i z → Contact.A Q i a) ∧
      ∃ e p q, PathReturn Q e p q ∧
      (Origin Q a ∨ ∃ i, ContactPath Q e p z i ∧ Q i x) ∧
      (∀ b c, PathReturn Q e b c → ∀ y i j, Contact.A Q z y →
        ContactPath Q e b y i → ContactPath Q e c x j → ReturnMatch Q e i j y a) ∧
      ∀ v, ReturnMatch Q e u z z v → ReturnMatch Q e v u z a) := by
  intro Q e f z
  obtain ⟨sym,ee,zero,point,_,cycle,_⟩ := cancel_four
  obtain ⟨⟨_,_,_,oe,_⟩,⟨_,_,_,oz,_⟩,ze,no,_⟩ := cancel_conflict
  have rot : hs_perp_motion Q (fun x y => y = turn x) := Double.rotation
  have fe : e = turn f := Double.across
  have ff : Q f f := (rot.1.edge fe fe).mpr ee
  have off (i : Vec Complex) (ei : Contact.A Q e i) :=
    hs_perp_line rot fe (frame_direction.mp ei)
  have ez : Contact.Agree Q e e z := (frame_directional sym).mpr (rb_shift_meet sym ee ze)
  have both : Contact.Agree Q f e z := fun i fi => (oe i fi).symm.trans (oz i fi)
  have diff : ¬ Contact.Row Q e z := fun eq => no (fun i _ => eq i)
  have edge : JointProjection Q e z e e := ⟨e,f,f,e,ee,ff,off,ee,both,
    .inl am_refl,.inl am_refl,fun _ _ => Iff.rfl,fun i ei => (ez i ei).symm⟩
  exact ⟨ee,zero,point,recovery_hermitian,cycle,rot,ez,both,diff,edge,
    fun h => diff (am_rev (pointlaw_row h (pointlaw_edge edge)))⟩

#print axioms pointlaw_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
