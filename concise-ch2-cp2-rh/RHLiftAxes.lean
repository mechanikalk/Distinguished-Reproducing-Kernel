import RHLiftContact
import RHSelfProjection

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Paired changes reach the live tests in the second direction
    by transport from the first. -/
theorem lift_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (ft : Contact.A Q f t) : Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t := by
  obtain ⟨u,tu⟩ := rot.1.left t
  have eu := (ir_aligned rot.1 fe tu).mp (frame_direction.mp ft)
  rcases contact_reach sym loop run eu with z|⟨_,_,p,h⟩
  · exact .inl ((rot.1.origin tu).mpr z)
  exact .inr ⟨_,_,ir_pair rot.1.flip p,e,u,fe,tu,h⟩

/-- Projecting onto a direction generated from a self-contact
    distinguishes silence from a witnessed contact there. -/
theorem lift_split (loop : Q k k)
    (reach : ∀ t, Contact.A Q k t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H k t)
    (project : ∀ x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a) (x : X) :
    sx_quiet Q k x ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  obtain ⟨a,ka,xa⟩ := project x
  rcases reach a ka with z|⟨_,_,p,h⟩
  · exact .inl fun t kt xt => z t ((xa t (frame_direction.mpr (rw_align kt))).mp xt)
  obtain ⟨t,kt⟩ := p.2.1.1 k
  have along := frame_direction.mpr ((p.2.1.2.2 kt k).mp am_unit)
  exact .inr ⟨t,along,(xa t along).mpr ((p.2.2 h kt).mp loop)⟩

/-- A hidden point and a blank are both outputs at the same axial input.
    Only the projection of the rotated corner is used. -/
theorem lift_hidden (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (project : ∀ k x, ∃ a, Contact.A Q k a ∧ Contact.Agree Q k x a)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (zero : Origin Q o) (de : Q d e) (df : Q d f)
    (ex : sx_quiet Q e x) (fx : sx_quiet Q f x) : Origin Q x := by
  obtain ⟨c,dc⟩ := rot.1.left d
  obtain ⟨b,fb,cb⟩ := project f c
  have ce := (rot.1.edge dc fe).mp df
  have input : ∃ a, Contact.A Q e a ∧ sx_quiet Q f a ∧ Contact.Agree Q d a b := by
    rcases lift_other sym loop run rot fe fb with z|⟨_,_,p,h⟩
    · exact ⟨b,.inr (fun ⟨t,_,bt⟩ => z t bt),fun t _ => z t,fun _ _ => Iff.rfl⟩
    obtain ⟨a,ea⟩ := p.1.1 e
    have ab := hs_pair_same sym (rb_shift_back p) ea h
      (rb_shift_meet sym (sym _ _ de) (sym _ _ df))
    have fa := oc_quiet sym p ea (show sx_quiet Q f e from fun t ft et =>
      rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ et))
    exact ⟨a,frame_direction.mpr ((p.1.2.2 ea e).mp am_unit),fa,(frame_directional sym).mpr ab⟩
  obtain ⟨a,along,fa,ab⟩ := input
  have out (y : X) (ey : sx_quiet Q e y) (fy : sx_quiet Q f y) : LocalStep Q e f a y := by
    have ay : Contact.Agree Q f a y := (frame_directional sym).mpr (fun t ft =>
      ⟨fun q => (fa t ft q).elim,fun q => (fy t ft q).elim⟩)
    have oc : Contact.Agree Q d o c := fun t dt =>
      ⟨fun q => (zero t q).elim,fun q =>
        (rot.2 d c dc t (total_aligned_flip (frame_direction.mp dt)) (sym _ _ q)).elim⟩
    have yo : Contact.Agree Q e y o := (frame_directional sym).mpr (fun t et =>
      ⟨fun q => (ey t et q).elim,fun q => (zero t q).elim⟩)
    exact ⟨d,de,df,ay,a,b,c,o,along,(fun _ _ => Iff.rfl),fb,ab,
      ce,(fun t ft => (cb t ft).symm),.inr (fun ⟨t,_,ot⟩ => zero t ot),oc,yo⟩
  have ax : Contact.A Q e x := by
    right
    rintro ⟨t,et,xt⟩
    have eq := test t a a x o (sym _ _ et) along (fun _ _ => Iff.rfl)
      (out x ex fx) (out o (fun t _ => zero t) (fun t _ => zero t))
    exact zero t ((eq t (.inl (fun _ => Iff.rfl))).mp xt)
  rcases contact_reach sym loop run (frame_direction.mp ax) with z|⟨_,_,q,g'⟩
  · exact z
  obtain ⟨v,ev⟩ := q.2.1.1 e
  have xv := (q.2.2 g' ev).mp loop
  obtain ⟨t,et,xt⟩ := rw_hit sym (rw_line.mpr ((q.2.1.2.2 ev e).mp am_unit)) xv
  exact (ex t et xt).elim

#print axioms lift_other
#print axioms lift_split
#print axioms lift_hidden
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
