import RHBlankCross

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- If every normalized pair starts in the row of f, every
    point silent at f has the blank as an answer. -/
theorem blank_collapse (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p)
    (fw : sx_quiet Q f w) : TestAt Q f e w o := by
  refine ⟨fun t _ => zero t,?_⟩
  intro p q pf qe quiet H G h a i oa pi
  have z := (sc_origin (repeat_paired.mp h) oa).mp zero
  have fp := all p q pf qe quiet
  have fi := (h.1.2.2 pi f).mp (.inl (fun t => (fp t).symm))
  exact ⟨fun h => (z q h).elim,fun h => ((spin_quiet sym).mp fw i fi (sym _ _ h)).elim⟩

/-- Perpendicularity is forced. An f-direction contact at e
    collapses every normalized pair to the same two rows, making
    the live middle point of the unit diagram indistinguishable
    from a blank at the test. -/
theorem blank_marks (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (zero : Origin Q o)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) (ff : Q f f)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) : sx_quiet Q f e := by
  obtain ⟨w,r,we,fw,step,fr,live⟩ := blank_step sym loop run zero eq ff share
  obtain ⟨_,m,ow,back⟩ := blank_travel sym loop run zero eq we fw step fr live
  have reach := blank_access sym zero (fun t h => blank_output sym share h zero)
  have one := blank_total share
  obtain ⟨v,fv⟩ := one f
  obtain ⟨j,ej⟩ := one e
  have vw := (fv.2 f w ff we fw Eq Eq (repeat_paired.mpr (sc_refl Q)) v f rfl rfl).mpr ff
  intro t ft et
  apply reach t (frame_direction.mpr (rw_align ft)) (fun z => z e (sym _ _ et))
  rintro ⟨_,_,a,h⟩
  obtain ⟨b,eb,bv⟩ := blank_across sym loop run zero eq ff we fw ej fv a h et
  have all : ∀ p q, Q p f → Q q e → sx_quiet Q p q → Contact.Row Q f p := by
    intro p q pf qe pq
    have vq := (fv.2 p q pf qe pq Eq Eq (repeat_paired.mpr (sc_refl Q)) v p rfl rfl).mpr pf
    have fq := blank_exclude sym loop zero (lift_two_axes eq) m ow back reach
      we qe (sym _ _ vw) (sym _ _ vq) eb bv
    have qw := lift_two_axes eq q w ((frame_directional sym).mpr (rb_shift_meet sym qe we))
      ((frame_directional sym).mpr fun i fi =>
        ⟨fun h => (fq i fi h).elim,fun h => (fw i fi h).elim⟩)
    have pw : sx_quiet Q p w := fun i pi wi => pq i pi ((qw i).mpr wi)
    exact blank_unique one ff pf we fw pw
  exact blank_output sym share (blank_collapse sym zero all fw) zero e we

/-- The perpendicularity of the marks and the silent-reading
    implication in the old turn criterion follow from the same
    equality. Both are derived before using a motion. -/
theorem blank_restore (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    sx_quiet Q f e ∧ ∀ x u, TestAt Q f e x u ↔ TurnAt Q f e x u := by
  obtain ⟨run,o,zero⟩ := blank_start sym loop roots eq share
  have fe := blank_marks sym loop run zero eq ff share
  exact ⟨fe,blank_test sym loop ff fe zero share⟩

#print axioms blank_collapse
#print axioms blank_marks
#print axioms blank_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
