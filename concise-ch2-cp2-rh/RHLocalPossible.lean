import RHLocalCrossing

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

/-- A refutation of every realization of a transverse reading
    would exclude the common contact for its partner. -/
theorem short_unit_possible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (fb : Contact.A Q f b) : ¬ ¬ ∃ c, Q c e ∧ Same Q f b c := by
  intro none
  rcases short_move sym loop whole rot fe fb with z|⟨_,_,p,h⟩
  · exact none ⟨e,loop,fun t ft => ⟨fun q => (z t q).elim,fun q =>
      (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ q)).elim⟩⟩
  obtain ⟨t,k⟩ := p.2.1.1 f
  have bt := (p.2.2 h k).mp ((rot.1.edge fe fe).mpr loop)
  apply local_cross_possible sym loop whole rot fe t (frame_direction.mpr ((p.2.1.2.2 k f).mp am_unit))
    (fun z => z b (sym _ _ bt))
  rintro ⟨c,ce,ct⟩
  exact none ⟨c,ce,rsl_read sym (rb_shift_back (sc_swap sym p)) k (rb_shift_meet sym bt ct)⟩

/-- A finite sequence of double-negated constructions gives
    double negation of the combined output at a specified input. -/
theorem short_cross_possible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (eu : Aligned Q e u) (x : X) : ¬ ¬ ∃ z, Same Q f x z ∧ Same Q e z u := by
  intro none
  have run := ((raw_whole sym loop).mp whole).1
  rcases contact_reach sym loop run eu with zero|⟨_,_,p,h⟩
  · obtain ⟨b,fb,xb⟩ := short_project sym loop whole rot fe x
    have miss : sx_quiet Q e b := by
      rcases short_move sym loop whole rot fe fb with z|⟨_,_,q,k⟩
      · exact fun t _ => z t
      exact oc_quiet sym q k (fun t et => hs_perp_line rot fe (rw_align et))
    exact none ⟨b,xb,fun t et => ⟨fun q => (miss t et q).elim,fun q => (zero t q).elim⟩⟩
  obtain ⟨w,wx⟩ := p.1.2.1 x
  obtain ⟨b,fb,wb⟩ := short_project sym loop whole rot fe w
  apply short_unit_possible sym loop whole rot fe fb
  rintro ⟨c,ce,bc⟩
  obtain ⟨z,cz⟩ := p.1.1 c
  have wc : Same Q f w c := fun t ft => (wb t ft).trans (bc t ft)
  exact none ⟨z,hs_pair_same sym (rb_shift_back p) wx cz wc,
    hs_pair_same sym (rb_shift_back p) cz h (rb_shift_meet sym ce loop)⟩

/-- Every individual diagram has a possible completion. This statement
    does not exchange double negation with a universal quantifier. -/
theorem local_step_possible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) (x : X) :
    ¬ ¬ ∃ u, LocalStep Q e f x u := by
  intro none
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  apply short_corner_possible sym loop rot fe
  rintro ⟨d,de,df⟩
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  obtain ⟨b,fb,ab,_⟩ := local_balance sym loop rot fe run de df ea
  apply short_unit_possible sym loop whole rot fe fb
  rintro ⟨c,ce,bc⟩
  obtain ⟨u,eu,cu⟩ := local_proxy sym loop zero rot fe whole cover (.inl rfl) de c
  apply short_cross_possible sym loop whole rot fe eu x
  rintro ⟨z,xz,zu⟩
  exact none ⟨z,d,de,df,(frame_directional sym).mpr xz,a,b,c,u,ea,xa,fb,
    (frame_directional sym).mpr ab,ce,(frame_directional sym).mpr bc,frame_direction.mpr eu,
    (frame_directional sym).mpr (fun t dt => (cu t dt).symm),(frame_directional sym).mpr zu⟩

#print axioms short_unit_possible
#print axioms short_cross_possible
#print axioms local_step_possible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
