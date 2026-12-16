import SignedAltOrder
import SignedOrbitForce

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

/-- No single paired action can send the predecessor n of the blank
    to a contact of e and a live transverse b to a contact of b.
    Otherwise x, the translate of b, would have a blank reading
    in its own direction in spite of being live. -/
theorem hs_alt_corner (s : hs_local_plane Q e o f R)
    (slide : Slide Q f N) (oe : N o e) (no : N n o)
    (fb : Aligned Q f b) (p : sc_pair Q A B)
    (nv : A n v) (bw : A b u) (ve : Q v e) (ub : Q u b) : False := by
  obtain ⟨x,bx⟩ := slide.toParallel.total b
  have ne := (hs_shift_marks s).1
  have en := (hs_shift_line s n).mp (fun t r q => s.2.1 t ((slide.along no t r).mp q))
  have eb := (hs_shift_dual s b).mpr fb
  have ex := (slide.toParallel.compare ne oe bx).mp (hs_col_equal (fun t _ => s.2.1 t) eb)
  have vx := (hs_read_aligned s.1 ex ((p.1.2.2 nv e).mp en)).mp ve
  have ux := (hs_read_aligned s.1 (slide.along bx) ((p.1.2.2 bw f).mp fb)).mp ub
  obtain ⟨t,tx⟩ := p.2.1.2.1 x
  have nb := rb_shift_meet s.1 ((p.2.2 nv tx).mpr vx) ((p.2.2 bw tx).mpr ux)
  have nx : ¬ Origin Q x := fun z => z v (s.1 _ _ vx)
  have ox := (slide.toParallel.compare nx no bx).mp (rsl_read s.1 (sc_swap s.1 p) tx nb)
  obtain ⟨a,xa,hit⟩ := hs_col_axis s nx
  exact s.2.1 a (((rw_same s.1).mpr ox a (rw_line.mpr xa)).mpr hit)

/-- Choose the contact of the first direction, then use the
    partner of that placement to locate a target on the second. -/
theorem hs_alt_targets (s : hs_local_plane Q e o f R)
    (slide : Slide Q f N) (oe : N o e) (no : N n o) :
    ∃ A B v u t, sc_pair Q A B ∧ A n v ∧ Q v e ∧
      Aligned Q f u ∧ ¬ Origin Q u ∧ A u t ∧ Q t f := by
  have en := (hs_shift_line s n).mp (fun t r q => s.2.1 t ((slide.along no t r).mp q))
  have nn : ¬ Origin Q n := by
    intro z
    have eo := pmx_row s.1 (pmx_of slide.toParallel) oe no (hs_shift_blank s.2.1 z)
    exact (hs_shift_marks s).1 (fun k q => s.2.1 k ((eo k).mp q))
  obtain ⟨v,ev,hit⟩ := hs_col_axis s (hs_shift_marks s).1
  obtain ⟨A,B,p,nv⟩ := hs_shift_orbit s nn (fun z => z e (s.1 _ _ hit))
    (hs_col_join s (hs_shift_marks s).1 (total_aligned_flip en) ev)
  obtain ⟨t,ft,ft'⟩ := hs_col_axis s (hs_shift_marks s).2.1
  obtain ⟨u,ut⟩ := p.1.2.1 t
  exact ⟨A,B,v,u,t,p,nv,s.1 _ _ hit,(p.1.2.2 ut f).mpr ft,
    fun z => (sc_origin p ut).mp z f (s.1 _ _ ft'),ut,s.1 _ _ ft'⟩

/-- Pull the repeated action on the first axis back to the other axis.
    The reference symmetry need only carry f to e. -/
theorem hs_alt_root (s : hs_local_plane Q e o f R) (test : hs_interchange Q e)
    (fu : Aligned Q f u) (nu : ¬ Origin Q u) :
    ∃ H G b, sc_pair Q H G ∧ H f b ∧ H b u := by
  have d := s.2.2.1.1
  have fe := s.2.2.2.1
  obtain ⟨a,ua⟩ := d.left u
  have ea := (ir_aligned d fe ua).mp fu
  have roots := hs_orbit_roots s.1 s.2.1 (fun all => s.2.2.2.2.1 (all f)) test
  obtain ⟨H,G,c,h,ec,ca⟩ := (roots a ea).resolve_left (fun z => nu ((d.origin ua).mpr z))
  obtain ⟨b,bc⟩ := d.right c
  exact ⟨_,_,b,ir_pair d.flip h,⟨e,c,fe,bc,ec⟩,⟨c,a,bc,ua,ca⟩⟩


/-- If H agreed with the reversed partner at e, it would be
    self-adjoint at every row. Move one of its factors across the
    transverse contact to get precisely the forbidden corner. -/
theorem hs_alt_phase (s : hs_local_plane Q e o f R)
    (slide : Slide Q f N) (oe : N o e) (test : hs_interchange Q e)
    (comm : hs_pair_order Q) :
    ∃ P T i j, pmv_pair Q P T ∧ P e i ∧ T j e ∧ ¬ SameRow Q i j := by
  obtain ⟨n,no⟩ := slide.toParallel.onto o
  obtain ⟨A,B,v,u,t,p,nv,ve,fu,nu,ut,tf⟩ := hs_alt_targets s slide oe no
  obtain ⟨H,G,b,h,fb,bu⟩ := hs_alt_root s test fu nu
  obtain ⟨i,ei⟩ := h.1.1 e
  obtain ⟨j,je⟩ := h.2.1.2.1 e
  refine ⟨H,G,i,j,pmv_of h,ei,je,?_⟩
  intro ij
  obtain ⟨w,bw⟩ := p.1.1 b
  obtain ⟨c,wc⟩ := h.1.1 w
  have tc := comm h p bu ut bw wc
  obtain ⟨r,rf⟩ := h.2.1.2.1 f
  have br := hs_alt_agree s (hs_shift_marks s).1 h (rb_shift_back (sc_swap s.1 h))
    ei je ij fb rf
  have wr := (h.2.2 wc rf).mpr ((tc f).mp tf)
  exact hs_alt_corner s slide oe no (h.1.aligned fb) p nv bw ve ((rw_column s.1 br).mpr wr)

#print axioms hs_alt_corner
#print axioms hs_alt_targets
#print axioms hs_alt_root
#print axioms hs_alt_phase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
