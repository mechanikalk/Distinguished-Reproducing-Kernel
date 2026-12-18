import RHLocalShort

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

/-- Transport the reference-axis reachability theorem to f. -/
theorem short_move (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (ft : Contact.A Q f t) :
    Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨u,tu⟩ := rot.1.left t
  have eu := (ir_aligned rot.1 fe tu).mp (frame_direction.mp ft)
  rcases contact_reach sym loop run eu with z|⟨_,_,p,h⟩
  · exact .inl ((rot.1.origin tu).mpr z)
  exact .inr ⟨_,_,ir_pair rot.1.flip p,e,u,fe,tu,h⟩

/-- Absence of a common contact would force the two marks onto
    the same direction, contrary to perpendicularity. -/
theorem local_cross_possible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (t : X) (ft : Contact.A Q f t) (live : ¬ Origin Q t) : ¬ ¬ ∃ d, Q d e ∧ Q d t := by
  obtain ⟨_,_,p,h⟩ := (short_move sym loop whole rot fe ft).resolve_left live
  intro none
  have along : Aligned Q e t := rw_align (.inr (fun ⟨d,ed,td⟩ =>
    none ⟨d,sym _ _ ed,sym _ _ td⟩))
  exact rot.2 f e fe e ((p.1.2.2 h e).mpr along) loop

/-- Each live transverse point t has a partner b on the same line.
    Transfer b to the unit axis. An output diagram there realizes
    its transverse reading at an actual contact of e. -/
theorem local_cross_of_axis (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (total : ∀ a, Contact.A Q e a → ∃ u, LocalStep Q e f a u)
    (t : X) (ft : Contact.A Q f t) (live : ¬ Origin Q t) : ∃ d, Q d e ∧ Q d t := by
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨_,_,p,h⟩ := (short_move sym loop whole rot fe ft).resolve_left live
  obtain ⟨b,fb⟩ := p.2.1.1 f
  obtain ⟨a,ea⟩ := p.2.1.1 e
  have ff := (rot.1.edge fe fe).mpr loop
  have bt := sym _ _ ((p.2.2 h fb).mp ff)
  have along := frame_direction.mpr ((p.2.1.2.2 ea e).mp am_unit)
  obtain ⟨_,d,de,df,_,i,j,c,_,ei,ai,fj,ij,ce,jc,_⟩ := total a along
  have ab := (frame_directional sym).mpr (hs_pair_same sym (rb_shift_back (sc_swap sym p))
    ea fb (rb_shift_meet sym (sym _ _ de) (sym _ _ df)))
  have same := early_conj_line sym loop run loop (frame_direction.mp along) (frame_direction.mp ei)
    ((frame_directional sym).mp ai)
  have bj := local_other_line sym loop rot fe run df
    (frame_direction.mpr ((p.2.1.2.2 fb f).mp am_unit)) fj (fun u du =>
      (ab u du).symm.trans ((same u).trans (ij u du)))
  exact ⟨c,ce,(jc t ft).mp ((bj t).mp bt)⟩

/-- A common contact with the appropriate partner supplies any
    transverse reading on the unit contact. -/
theorem short_unit (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (cross : ∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t)
    (fb : Contact.A Q f b) : ∃ c, Q c e ∧ Same Q f b c := by
  rcases short_move sym loop whole rot fe fb with z|⟨_,_,p,h⟩
  · exact ⟨e,loop,fun t ft => ⟨fun q => (z t q).elim,fun q =>
      (rot.2 f e fe t (total_aligned_flip (rw_align ft)) (sym _ _ q)).elim⟩⟩
  obtain ⟨t,k⟩ := p.2.1.1 f
  have bt := (p.2.2 h k).mp ((rot.1.edge fe fe).mpr loop)
  obtain ⟨c,ce,ct⟩ := cross t (frame_direction.mpr ((p.2.1.2.2 k f).mp am_unit))
    (fun z => z b (sym _ _ bt))
  exact ⟨c,ce,rsl_read sym (rb_shift_back (sc_swap sym p)) k (rb_shift_meet sym bt ct)⟩

theorem short_project (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (x : X) :
    ∃ b, Contact.A Q f b ∧ Same Q f x b := by
  obtain ⟨y,xy⟩ := rot.1.left x
  obtain ⟨v,ev,yv⟩ := raw_projection sym loop whole y
  obtain ⟨b,bv⟩ := rot.1.right v
  exact ⟨b,frame_direction.mpr ((ir_aligned rot.1 fe bv).mpr (frame_direction.mp ev)),
    hs_turn_same rot.1.flip fe xy bv ((frame_directional sym).mp yv)⟩

/-- Normalize the first reading to the unit if possible, realize the
    second reading there, and undo the change of scale. -/
theorem short_cross (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (cross : ∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t)
    (eu : Aligned Q e u) (x : X) : ∃ z, Same Q f x z ∧ Same Q e z u := by
  have run := ((raw_whole sym loop).mp whole).1
  rcases contact_reach sym loop run eu with zero|⟨_,_,p,h⟩
  · obtain ⟨b,fb,xb⟩ := short_project sym loop whole rot fe x
    have miss : sx_quiet Q e b := by
      rcases short_move sym loop whole rot fe fb with z|⟨_,_,q,k⟩
      · exact fun t _ => z t
      exact oc_quiet sym q k (fun t et => hs_perp_line rot fe (rw_align et))
    exact ⟨b,xb,fun t et => ⟨fun q => (miss t et q).elim,fun q => (zero t q).elim⟩⟩
  obtain ⟨w,wx⟩ := p.1.2.1 x
  obtain ⟨b,fb,wb⟩ := short_project sym loop whole rot fe w
  obtain ⟨c,ce,bc⟩ := short_unit sym loop whole rot fe cross fb
  obtain ⟨z,cz⟩ := p.1.1 c
  have wc : Same Q f w c := fun t ft => (wb t ft).trans (bc t ft)
  exact ⟨z,hs_pair_same sym (rb_shift_back p) wx cz wc,
    hs_pair_same sym (rb_shift_back p) cz h (rb_shift_meet sym ce loop)⟩

/-- Totality of the local diagram amounts precisely to realizing
    the transverse common contacts. The reverse implication has
    no input describing a change of the plane. -/
theorem local_total_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) :
    (∀ x, ∃ u, LocalStep Q e f x u) ↔
    ∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t := by
  constructor
  · exact fun total => local_cross_of_axis sym loop whole rot fe (fun a _ => total a)
  intro cross x
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  obtain ⟨d,de,df⟩ := cross f (.inl (fun _ => Iff.rfl))
    (fun z => (rot.1.origin fe).mp z e loop)
  obtain ⟨a,ea,xa⟩ := raw_projection sym loop whole x
  obtain ⟨b,fb,ab,_⟩ := local_balance sym loop rot fe run de df ea
  obtain ⟨c,ce,bc⟩ := short_unit sym loop whole rot fe cross fb
  obtain ⟨u,eu,cu⟩ := local_proxy sym loop zero rot fe whole cover (.inl rfl) de c
  obtain ⟨z,xz,zu⟩ := short_cross sym loop whole rot fe cross eu x
  exact ⟨z,d,de,df,(frame_directional sym).mpr xz,a,b,c,u,ea,xa,fb,
    (frame_directional sym).mpr ab,ce,(frame_directional sym).mpr bc,frame_direction.mpr eu,
    (frame_directional sym).mpr (fun t dt => (cu t dt).symm),(frame_directional sym).mpr zu⟩

theorem local_total_axis_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x) :
    (∀ x, ∃ u, LocalStep Q e f x u) ↔ (∀ a, Contact.A Q e a → ∃ u, LocalStep Q e f a u) :=
  ⟨fun all a _ => all a,fun axis => (local_total_iff sym loop whole rot fe cover).mpr
    (local_cross_of_axis sym loop whole rot fe axis)⟩

#print axioms short_move
#print axioms local_cross_possible
#print axioms local_cross_of_axis
#print axioms short_unit
#print axioms short_project
#print axioms short_cross
#print axioms local_total_iff
#print axioms local_total_axis_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
