import RHEarlyConjSilent
import RHEarlyCorner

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


/-- A change carrying e to its double turn carries that double
    turn back to e. -/
theorem early_conj_cancel (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (da : R d a) (h : sc_pair Q H G) (ea : H e a) (ab : H a b) :
    SameRow Q b e := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have na := early_square_mark sym loop zero rot fe slide oe run cover nf ed da
  obtain ⟨c,nc⟩ := h.1.1 n
  have cb := rw_pair_congr h nc ab na
  obtain ⟨u,cu⟩ := rot.1.left c
  obtain ⟨v,uv⟩ := rot.1.left u
  have va := early_conj_twice sym loop zero rot fe slide oe run h nf fe nc cu uv ea
  intro t
  obtain ⟨i,ti⟩ := rot.1.left t
  obtain ⟨j,ij⟩ := rot.1.left i
  exact (cb t).symm.trans ((rot.1.edge cu ti).trans ((rot.1.edge uv ij).trans
    ((va j).trans ((rot.1.edge da ij).symm.trans (rot.1.edge ed ti).symm))))

/-- A blank diagonal at the translated point makes the square of
    the root carry b onto the partner image of f. Compare b with
    the predecessor through the same slide. -/
theorem early_conj_cube (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (da : R d a) (h : sc_pair Q H G) (ei : H e i) (ia : H i a)
    (fb : H f b) (bx : N b x) (xe : Q x e) (read : RawRead Q e x x o)
    (bc : H b c) (ct : H c t) (fr : G f r) : SameRow Q t r := by
  obtain ⟨n,nf⟩ := rot.1.right f
  obtain ⟨l,lo⟩ := slide.toParallel.onto o
  have la := am_trans (am_rev (hs_slide_preimage sym rot fe zero slide oe lo nf))
    (early_square_mark sym loop zero rot fe slide oe run cover nf ed da)
  have silent := early_diag_silent sym loop zero rot fe run cover xe read
  have bl := (slide.toParallel.compare (fun z => z e xe) bx lo).mpr silent
  have ba : Same Q x b a := fun v xv => (bl v xv).trans (la v)
  have sq := sc_join h h
  obtain ⟨j,aj⟩ := sq.1.1 a
  have je := early_conj_cancel sym loop zero rot fe slide oe run cover ed da sq ⟨i,ei,ia⟩ aj
  obtain ⟨u,ux⟩ := sq.2.1.2.1 x
  have au := (sq.2.2 aj ux).mpr ((je x).mpr (sym _ _ xe))
  have xu' := (sq.2.1.2.2 ux x).mpr am_unit
  have bu := ((rw_same sym).mpr ba u (rw_line.mpr xu')).mpr au
  have tx := (sq.2.2 ⟨c,bc,ct⟩ ux).mp bu
  have ft := (sq.1.2.2 ⟨c,bc,ct⟩ f).mp ((h.1.2.2 fb f).mp am_unit)
  have tb := (hs_read_aligned sym (slide.along bx) ft).mpr tx
  have br := (h.2.2 fb fr).mp ((rot.1.edge fe fe).mpr loop)
  have tr := (h.2.1.2.2 fr t).mp (total_aligned_flip ft)
  exact ge_touch tr tb (sym _ _ br)

/-- The root agrees with its inverse partner exactly when the
    translated point made from that root has blank diagonal. -/
theorem early_corner_iff (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e)
    (slide : Slide Q f N) (oe : N o e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (ed : R e d) (da : R d a) (h : sc_pair Q H G) (ei : H e i) (ia : H i a)
    (je : G j e) (fb : H f b) (bx : N b x) :
    SameRow Q i j ↔ RawRead Q e x x o := by
  obtain ⟨n,nf⟩ := rot.1.right f
  have en := (cover n).resolve_left (fun ⟨t,ft,nt⟩ => hs_perp_line rot nf (rw_align ft) nt)
  have nn := (rot.1.edge nf nf).mpr ((rot.1.edge fe fe).mpr loop)
  obtain ⟨U,_,p,k⟩ := (contact_reach sym loop run en).resolve_left (fun z => z n nn)
  have df : ir_push R U d f := ⟨e,n,ed,nf,k⟩
  have first := early_root_corner sym loop zero rot fe slide oe run cover ed da
    (ir_pair rot.1 p) df h ei ia je fb bx
  refine ⟨first.2,?_⟩
  intro read
  obtain ⟨c,bc⟩ := h.1.1 b
  obtain ⟨t,ct⟩ := h.1.1 c
  obtain ⟨r,fr⟩ := h.2.1.1 f
  have tr := early_conj_cube sym loop zero rot fe slide oe run cover ed da
    h ei ia fb bx first.1 read bc ct fr
  have sq := sc_join h h
  obtain ⟨u,au⟩ := sq.1.1 a
  have ue := early_conj_cancel sym loop zero rot fe slide oe run cover ed da sq ⟨i,ei,ia⟩ au
  obtain ⟨_,g,sat⟩ := ge_saturate (sc_join h sq)
  have ie := sat _ _ _ ⟨a,ia,au⟩ ue
  have fr' := sat _ _ _ ⟨b,fb,c,bc,ct⟩ tr
  have test := sc_join g (rb_shift_back (sc_swap sym h))
  rcases pmv_spread sym (pmv_of test) ⟨e,ie,je⟩ with row|apart
  · exact row
  have fi := rw_align (apart f f ⟨r,fr',fr⟩ am_refl)
  exact (rot.2 f e fe e (total_aligned_flip ((h.1.2.2 ei f).mpr fi)) loop).elim

#print axioms early_conj_cancel
#print axioms early_conj_cube
#print axioms early_corner_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
