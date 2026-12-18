import RHExactCriterion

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


/-- Four points pass exact return of every cell, the composition law,
    recognition, and exact comparison for every change preserving
    shared contacts. Two distinct rows agree on independent directions. -/
theorem exact_four :
    ∃ (Q : Bool × Bool → Bool × Bool → Prop) (e : Bool × Bool),
    Q e e ∧ (∃ x y, ¬ Q x y) ∧
    (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) ∧
    (∀ a v, (∃ t, Q a t) → KeepsShared Q a v → ExactChange Q a v) ∧
    (∀ x k, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∃ d, Q d d ∧ ¬ Contact.Row Q e d ∧ ¬ Contact.A Q e d ∧
      Contact.Agree Q e e d ∧ Contact.Agree Q d e d) ∧
    (¬ ∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    (¬ ∃ i K L, rax_solution Q i K L) ∧ ¬ Concise.ContactInput.datum Q := by
  obtain ⟨Q,e,h,point,loops,bad,no⟩ := silence_example
  have common := silence_mutual h
  have law := exact_uniform common
  obtain ⟨r,ee,project,join,cycle,f,perp,_⟩ := common
  obtain ⟨sym,p⟩ := echo_contact.mpr r
  have comm : hs_pair_order Q := (diag_products r ee).mpr cycle
  obtain ⟨d,de,df⟩ := silence_joint sym p ee (fun x => (perp x).2) join
  have miss := (perp e).1.mp (.inl am_refl) f (.inl am_refl)
  have dd := loops d e de
  have diff (row : Contact.Row Q e d) := miss ((row f).mpr df)
  have off (ed : Contact.A Q e d) := diff (ge_touch (frame_direction.mp ed) ee de)
  exact ⟨Q,e,ee,⟨e,f,miss⟩,(exact_cells ee).mpr ⟨r,comm,project⟩,law,
    fun _ _ live => live.elim (fun _ hit => exact_upgrade sym p comm hit),point,
    ⟨d,dd,diff,off,(frame_directional sym).mpr (rb_shift_meet sym ee de),
      (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ de) dd)⟩,
    fun eq => exact_exception sym p eq ee de df miss dd,bad,no⟩

/-- The constant one-point table satisfies the three consistency
    rules. The missing contact condition excludes it. -/
theorem exact_full :
    ∃ (Q : Unit → Unit → Prop) (e : Unit),
    (∀ x y, Q x y) ∧ (∀ k t x, Q k t → ∃ v, ReturnedCell Q k x v) ∧
    (∀ x y, ∃ k t, Q k t ∧ Contact.Agree Q k x y ∧
      ∀ l, Contact.Agree Q l x y → Contact.Row Q x y ∨ Contact.A Q k l) ∧
    (∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v → CrossReading Q e f d e z v) ∧ ¬ ∃ K L, rax_solution Q e K L := by
  let Q := fun (_ _ : Unit) => True
  have all (x y : Unit) : Q x y := True.intro
  have row (x y : Unit) : Contact.Row Q x y := fun _ => Iff.rfl
  have dir (x y : Unit) : Contact.A Q x y := .inl (row x y)
  have share (x y u v : Unit) : SharedContact Q x y u v :=
    ⟨dir u v,x,y,all x x,all u x,dir x y,all y y,all v y⟩
  have path (a v x u : Unit) : ContactPath Q a v x u :=
    ⟨fun i => ⟨fun _ => dir i u,fun _ => dir i x⟩,.inr ⟨a,v,share a v a v,share a v x u⟩⟩
  have change (a v : Unit) : ExactChange Q a v :=
    ⟨fun x => ⟨x,path a v x x⟩,fun t => ⟨t,fun _ h => h,fun _ _ _ _ _ _ _ _ _ => Iff.rfl⟩⟩
  refine ⟨Q,(),all,fun k _ x _ => ⟨x,fun _ _ => Iff.rfl,Iff.rfl,.inr
    (fun y _ _ _ => ⟨y,dir y x,path y x y y,change y x⟩)⟩,
    fun x y => ⟨x,y,all x y,fun _ _ => Iff.rfl,fun _ _ => .inl (row x y)⟩,
    fun f _ quiet => (quiet () (dir () ()) (all f ())).elim,?_⟩
  intro sol
  obtain ⟨_,⟨x,y,miss⟩,_⟩ := exact_needed ⟨all () (),sol⟩
  exact miss (all x y)

#print axioms exact_four
#print axioms exact_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
