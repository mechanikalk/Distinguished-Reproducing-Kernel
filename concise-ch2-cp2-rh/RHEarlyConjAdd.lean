import RHEarlyConjShift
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
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Additive compatibility of the recovered adjoint. The two
    slides can be arbitrary witnesses of their sums. The proof
    uses comparisons at the transverse corner and its perpendicular. -/
theorem early_conj_add (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (ex : Aligned Q e x) (ab : RawRead Q e a e b) (xy : RawRead Q e x e y)
    (sum : AxisSum Q f o a x u) (other : AxisSum Q f o b y v) :
    RawRead Q e u e v := by
  have ea := axis_sum_axis zero cover sum
  have eu := axis_sum_closed sym loop zero rot fe run cover sum ex
  have ev := axis_sum_closed sym loop zero rot fe run cover other (frame_direction.mp xy.1)
  obtain ⟨M,m,oa,xu⟩ := sum
  obtain ⟨G,g,ob,yv⟩ := other
  obtain ⟨p,fp⟩ := slide.toParallel.total f
  obtain ⟨d,pd⟩ := rot.1.left p
  have ne : ¬ Origin Q e := fun z => z e loop
  have of' : Same Q e o f := fun t et =>
    ⟨fun q => (zero t q).elim,fun q => (hs_perp_line rot fe (rw_align et) q).elim⟩
  have pe := ((slide.toParallel.compare ne oe fp).mp of' e (.inl rfl)).mp loop
  have nd : ¬ Origin Q d := fun z => (rot.1.origin pd).mpr z e pe
  obtain ⟨l,k,lk,lo,ol⟩ := early_conj_origin sym loop zero rot fe slide oe run cover both
    fp pd ea ab m g oa ob
  obtain ⟨b',i,j,xb,ij,xi,bj,io⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd ex
  have yb := raw_unique sym loop run xy xb
  obtain ⟨z,w,zw,uz,vw,iz⟩ := early_conj_shift sym loop rot fe run cover m g ij xi
    (fun t et => (yb t).trans (bj t et)) xu yv
  have zl := early_conj_parallel rot m g nd zw lk iz ol io
  obtain ⟨c,r,s,uc,rs,ur,cs,ro⟩ := early_conj_point sym loop zero rot fe slide oe run fp pd eu
  have dr : Same Q d z r := fun t dt => (zl t dt).trans ((lo t dt).trans (ro t dt).symm)
  obtain ⟨_,_,h,ou,_⟩ := axis_sum_total sym loop zero run slide oe eu o
  have zr := early_two_reads sym loop zero rot fe run cover h ou uz ur pd (sym _ _ pe) dr
  have ws : Same Q e w s := hs_turn_same rot.1 fe zw rs (fun t _ => zr t)
  have cv : Same Q e c v := fun t et => (cs t et).trans ((ws t et).symm.trans (vw t et).symm)
  exact early_rename sym loop run uc
    (early_conj_line sym loop run loop (frame_direction.mp uc.1) ev cv)

#print axioms early_conj_add
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
