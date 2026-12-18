import RHReadingUnit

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


/-- If the square root of the double perpendicular turn agrees
    with its inverse partner at the mark, it coincides with the
    perpendicular turn on this one translated point, up to rows.
    Every diagonal test there must then miss. -/
theorem early_root_corner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (da : R d a) (m : sc_pair Q A B) (df : A d f)
    (h : sc_pair Q H G) (ei : H e i) (ia : H i a) (je : G j e)
    (fb : H f b) (bx : N b x) :
    Q x e ∧ (SameRow Q i j → RawRead Q e x x o) := by
  have ne : ¬ Origin Q e := fun z => z e loop
  have ob : Same Q e o b := by
    have qb := oc_quiet sym h fb (fun t et => hs_perp_line rot fe (rw_align et))
    exact fun t et => ⟨fun q => (zero t q).elim,fun q => (qb t et q).elim⟩
  have ex := (slide.toParallel.compare ne oe bx).mp ob
  refine ⟨(ex e (.inl rfl)).mp loop,?_⟩
  intro ij
  have nf : ¬ Origin Q f := fun z => ne ((rot.1.origin fe).mp z)
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  have axes : ∀ {u}, Aligned Q e u → SameRow Q o u ∨ ∃ L J, pmv_pair Q L J ∧ L e u :=
    fun hu => hs_closure_axes zero sym (repeat_closure sym loop run) hu
  obtain ⟨p,bp⟩ := rot.1.left b
  have pi := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij fb fe bp ei
  obtain ⟨r,br⟩ := h.1.1 b
  obtain ⟨s,rs⟩ := rot.1.left r
  obtain ⟨l,pl⟩ := h.1.1 p
  have sl := hs_root_commutes sym rot fe zero slide oe axes off h ei je ij br bp rs pl
  have la := rw_pair_congr h pl ia pi
  have dr : SameRow Q d r := by
    intro t
    obtain ⟨u,tu⟩ := rot.1.left t
    exact (rot.1.edge da tu).trans (((sl u).trans (la u)).symm.trans (rot.1.edge rs tu).symm)
  obtain ⟨v,xv⟩ := rot.1.left x
  obtain ⟨y,yv⟩ := h.1.2.1 v
  have pv := hs_turn_same rot.1 fe bp xv (slide.along bx)
  have ey : Same Q e e y :=
    hs_pair_same sym h ei yv (fun t et => (pi t).symm.trans (pv t et))
  have dv := rsl_read sym m df (hs_turn_same rot.1 ed ed xv ex)
  have by' : Same Q f b y :=
    hs_pair_same sym h br yv (fun t ft => (dr t).symm.trans (dv t ft))
  have xy := hs_corner_row sym rot fe zero slide oe am_unit loop cover ed m df h fb bx ey by'
  refine ⟨.inr (fun ⟨t,_,ot⟩ => zero t ot),?_,.inl zero⟩
  intro U V pair u z xu _
  have line := ((repeat_paired.mp pair).1.2.2 xu x).mp am_unit
  obtain ⟨t,ut,tx⟩ := total_aligned_flip line
  have uy : Aligned Q u y := ⟨t,ut,fun q => (tx q).trans (xy q)⟩
  have miss := hs_perp_line rot xv (total_aligned_flip ((h.1.2.2 yv u).mp uy))
  exact ⟨fun q => (miss (sym _ _ q)).elim,fun q => (zero z (sym _ _ q)).elim⟩

#print axioms early_root_corner
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
