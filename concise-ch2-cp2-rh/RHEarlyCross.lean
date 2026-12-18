import RHEarlyAddLaws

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

/-- Changing both inputs by the same contact symmetry carries a
    slide to a slide fixing the transported direction. -/
theorem early_push (d : Bridge Q Q R) (fe : R f e) (m : Slide Q f M) :
    Slide Q e (fun x y => ∃ a b, R a x ∧ M a b ∧ R b y) := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro x
    obtain ⟨a,ax⟩ := d.right x
    obtain ⟨b,ab⟩ := m.toParallel.total a
    obtain ⟨y,by'⟩ := d.left b
    exact ⟨y,a,b,ax,ab,by'⟩
  · intro y
    obtain ⟨b,by'⟩ := d.right y
    obtain ⟨a,ab⟩ := m.toParallel.onto b
    obtain ⟨x,ax⟩ := d.left a
    exact ⟨x,a,b,ax,ab,by'⟩
  · rintro k x y u v nk ⟨a,b,ax,ab,bu⟩ ⟨c,l,cy,cl,lv⟩
    obtain ⟨t,tk⟩ := d.right k
    have nt : ¬ Origin Q t := fun z => nk ((d.origin tk).mp z)
    have cmp := m.toParallel.compare nt ab cl
    exact ⟨fun h => hs_turn_same d tk bu lv (cmp.mp (hs_turn_same d.flip tk ax cy h)),
      fun h => hs_turn_same d tk ax cy (cmp.mpr (hs_turn_same d.flip tk bu lv h))⟩
  rintro x y ⟨a,b,ax,ab,by'⟩
  exact hs_turn_same d fe ax by' (m.along ab)

/-- The first coordinate of any point is reached by a slide of the
    blank. A positive test suffices to construct the representative. -/
theorem early_coordinate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ A a, Slide Q f A ∧ A o a ∧ Same Q e x a := by
  have nf : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  rcases hs_axis_split sym rot fe zero (hs_closure_axes zero sym (repeat_closure sym loop run))
    off cover x with ⟨t,et,xt⟩|silent
  · obtain ⟨a,ea,xa⟩ := reading_hit sym loop run (frame_direction.mpr (rw_align et)) xt
    obtain ⟨_,A,m,oa,_⟩ := axis_sum_total sym loop zero run slide oe (frame_direction.mp ea) o
    exact ⟨A,a,m,oa,(frame_directional sym).mp xa⟩
  obtain ⟨A,m,oo,_⟩ := axis_sum_left (Q:=Q) o f o
  exact ⟨A,o,m,oo,fun t et =>
    ⟨fun h => (silent t et h).elim,fun h => (zero t h).elim⟩⟩

/-- Rotate a first-coordinate slide to obtain the second coordinate.
    The common starting point is any chosen blank. -/
theorem early_coordinate_other (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ B b, Slide Q e B ∧ B o b ∧ Same Q f x b := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  obtain ⟨u,ux⟩ := rot.1.right x
  obtain ⟨A,a,m,oa,ua⟩ := early_coordinate sym loop zero rot fe run cover slide oe u
  obtain ⟨r,ro⟩ := rot.1.right o
  have zr := (rot.1.origin ro).mpr zero
  have er : SameRow Q o r := fun t =>
    ⟨fun q => (zero t q).elim,fun q => (zr t q).elim⟩
  obtain ⟨v,rv⟩ := m.toParallel.total r
  have av := pmx_row sym (pmx_of m.toParallel) oa rv er
  obtain ⟨b,vb⟩ := rot.1.left v
  have uv : Same Q e u v := fun t et => (ua t et).trans (av t)
  exact ⟨_,b,early_push rot.1 fe m,⟨r,v,ro,rv,vb⟩,hs_turn_same rot.1 nf ux vb (rsl_read sym p h uv)⟩

/-- Compose the two slides. Together they carry the blank onto the
    requested point, including the chosen output name. -/
theorem early_cross_total (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) (x : X) :
    ∃ A B, Slide Q f A ∧ Slide Q e B ∧ Chain A B o x := by
  obtain ⟨A,a,m,oa,xa⟩ := early_coordinate sym loop zero rot fe run cover slide oe x
  obtain ⟨B,b,n,ob,xb⟩ := early_coordinate_other sym loop zero rot fe run cover slide oe x
  obtain ⟨v,av⟩ := n.toParallel.total a
  have live : ¬ Origin Q f := fun z => (rot.1.origin fe).mp z e loop
  have bv := (n.toParallel.compare live ob av).mp (m.along oa)
  have xv := both x v
    ((frame_directional sym).mpr (fun t et => (xa t et).trans (n.along av t et)))
    ((frame_directional sym).mpr (fun t ft => (xb t ft).trans (bv t ft)))
  exact ⟨A,_,m,axis_slide_sat n,a,oa,v,av,am_rev xv⟩

#print axioms early_push
#print axioms early_coordinate
#print axioms early_coordinate_other
#print axioms early_cross_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
