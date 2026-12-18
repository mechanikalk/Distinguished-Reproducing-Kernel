import RHEarlyAcross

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

/-- The unit direction and the perpendicular of any contact of the
    unit separate all rows. -/
theorem early_unit_perp (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (ce : Q c e) (cd : R c d) :
    Generation.Separates Q e d := by
  intro x y ex dx
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨v,vy⟩ := rot.1.right y
  exact (ir_push_row rot.1 ux vy).mp (early_separate_f sym loop zero rot fe run cover slide oe ce
    (hs_turn_same rot.1.flip fe ux vy ex) (hs_turn_same rot.1.flip cd ux vy dx))

/-- A point missed by c and its perpendicular is blank when the
    diagonal at c is live. Any positive marked reading would put
    the point in the paired orbit of c, contradicting that diagonal. -/
theorem early_perp_blank (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o)
    (cx : Same Q c x o) (dx : Same Q d x o) : SameRow Q x o := by
  have sep : Generation.Separates Q e d := early_unit_perp sym loop zero rot fe run cover slide oe ce cd
  refine sep ?_ dx
  intro t et
  refine ⟨?_,fun q => (zero t q).elim⟩
  intro xt
  obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
  have read := (frame_directional sym).mp xa
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (frame_direction.mp ea)).resolve_left
    (fun z => z t ((read t et).mp xt))
  obtain ⟨w,cw⟩ := p.1.1 c
  have wa := hs_pair_same sym (rb_shift_back p) cw h (rb_shift_meet sym ce loop)
  have silent : sx_quiet Q d w :=
    oc_quiet sym p cw (fun l dl => hs_perp_line rot cd (rw_align dl))
  have xw := sep (fun l el => (read l el).trans (wa l el).symm) (fun l dl =>
    ⟨fun q => (zero l ((dx l dl).mp q)).elim,fun q => (silent l dl q).elim⟩)
  obtain ⟨v,ov⟩ := p.1.1 o
  have zv := (sc_origin p ov).mp zero
  have co : Same Q c c o := hs_pair_same sym p cw ov (fun l cl =>
    ⟨fun q => (zero l ((cx l cl).mp ((xw l).mpr q))).elim,fun q => (zv l q).elim⟩)
  apply False.elim
  apply live
  refine ⟨.inr (fun ⟨l,_,ol⟩ => zero l ol),?_,.inl zero⟩
  intro H G r i j ci _
  have line := (r.1.2.2 ci c).mp (.inl (fun _ => Iff.rfl))
  exact ⟨fun hit => (zero i (((frame_directional sym).mpr co i line).mp (sym _ _ hit))).elim,
    fun hit => (zero j (sym _ _ hit)).elim⟩

/-- A pair of points sharing both readings can be translated back
    to a point missed by both directions and the blank itself. -/
theorem early_perp_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) :
    Generation.Separates Q c d := by
  intro x y cx dx
  obtain ⟨A,B,m,n,oy⟩ := early_cross_total sym loop zero rot fe run cover both slide oe y
  have p := chain_parallel m.toParallel n.toParallel
  obtain ⟨u,ux⟩ := p.onto x
  have nc : ¬ Origin Q c := fun z => z e ce
  have nd : ¬ Origin Q d := fun z => nc ((rot.1.origin cd).mpr z)
  have uo := early_perp_blank sym loop zero rot fe run cover slide oe ce cd live
    ((p.compare nc ux oy).mpr cx) ((p.compare nd ux oy).mpr dx)
  exact pmx_row sym (pmx_of p) ux oy uo

/-- Arbitrary readings in the two directions are jointly realized
    and they determine a unique row. -/
theorem early_perp_coordinates (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (whole : WholeReading Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (ce : Q c e) (cd : R c d) (live : ¬ RawRead Q e c c o) :
    Generation.Crossing Q c d ∧ Generation.Separates Q c d := by
  have run := ((raw_whole sym loop).mp whole).1
  refine ⟨?_,early_perp_separate sym loop zero rot fe run cover both slide oe ce cd live⟩
  intro x y
  obtain ⟨z,yz,zx⟩ := early_cross_perp sym loop zero rot fe whole cover both slide oe ce cd live y x
  exact ⟨z,fun t ct => (zx t ct).symm,fun t dt => (yz t dt).symm⟩

#print axioms early_unit_perp
#print axioms early_perp_blank
#print axioms early_perp_separate
#print axioms early_perp_coordinates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
