import SignedColFree
import SignedColAxes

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

/-- Transport the quiet test on the direction side of a paired action. -/
theorem hs_alt_quiet (s : hs_local_plane Q e o f R)
    (h : sc_pair Q H G) (xa : H x a) (qt : sx_quiet Q a t) : sx_quiet Q x t := by
  have low := hs_col_equal qt (show sx_quiet Q a o from fun u _ => s.2.1 u)
  have back := rsl_read s.1 (rb_shift_back h) xa low
  exact fun u r tu => s.2.1 u ((back u r).mp tu)

/-- A blank probe gives two false readings. For any live probe,
    reverse its empty test and apply preservation of equal readings. -/
theorem hs_alt_read (s : hs_local_plane Q e o f R)
    (m : Generation.Parallel Q N) (xa : N x a) (ob : N o b)
    (qt : sx_quiet Q x t) : Q a t ↔ Q b t := by
  rcases hs_col_status s t with z|nt
  · exact ⟨fun q => (z a (s.1 _ _ q)).elim,fun q => (z b (s.1 _ _ q)).elim⟩
  exact hs_parallel_read s.1 m xa ob (hs_col_equal (hs_shift_empty s nt qt)
    (fun u _ => s.2.1 u))

/-- The two ends of a slide relate the two slots of an arbitrary
    incidence predicate with empty radial pairs. Its sections need
    neither specified representatives nor inverse images. -/
theorem hs_alt_swap (s : hs_local_plane Q e o f R) (sec : hs_sections Q S)
    (slide : Slide Q f N) (oe : N o e) (no : N n o)
    (h : sc_pair Q H G) (ea : H e a) (yb : H y b) : S a y ↔ S b n := by
  obtain ⟨z,zy⟩ := slide.toParallel.onto y
  obtain ⟨i,row⟩ := sec.2.1 a
  have ai : sx_quiet Q a i := fun u r iu =>
    sec.2.2 a u (rw_align r) ((row u).mpr (s.1 _ _ iu))
  have fi := (hs_shift_dual s i).mp (hs_alt_quiet s h ea ai)
  have first : S a y ↔ S a z :=
    (row y).trans ((((rw_same s.1).mpr (slide.along zy) i (rw_line.mpr fi)).symm).trans
      (row z).symm)
  obtain ⟨p,col⟩ := sec.1 z
  obtain ⟨c,cp⟩ := h.2.1.2.1 p
  have zp : sx_quiet Q z p := fun u r pu =>
    sec.2.2 u z (total_aligned_flip (rw_align r)) ((col u).mpr (s.1 _ _ pu))
  have zc := oc_quiet s.1 (rb_shift_back (sc_swap s.1 h)) cp zp
  have ey := (hs_alt_read s slide.toParallel zy oe zc).symm
  have middle : S a z ↔ S b z := (col a).trans
    ((h.2.2 ea cp).symm.trans (ey.trans ((h.2.2 yb cp).trans (col b).symm)))
  obtain ⟨j,last⟩ := sec.2.1 b
  have bj : sx_quiet Q b j := fun u r ju =>
    sec.2.2 b u (rw_align r) ((last u).mpr (s.1 _ _ ju))
  have zn := hs_alt_read s (parallel_reverse slide.toParallel) zy no (hs_alt_quiet s h yb bj)
  exact first.trans (middle.trans ((last z).trans (zn.trans (last n).symm)))

/-- Rebase at the first input and construct its slide from the
    movement of triples. The identity action cancels the predecessor. -/
theorem hs_alt_balance (s : hs_local_plane Q e o f R)
    (hom : ∀ x, ∃ G, hs_col_action Q G ∧ G o x)
    (sec : hs_sections Q S) (h : sc_pair Q H G) (xa : H x a) (yb : H y b) :
    S a y ↔ S x b := by
  rcases hs_col_status s x with zx|nx
  · have za := (sc_origin h xa).mp zx
    exact ⟨fun q => (sec.2.2 a y (hs_col_blank za y) q).elim,
      fun q => (sec.2.2 x b (hs_col_blank zx b) q).elim⟩
  obtain ⟨l,T,p⟩ := hs_local_any s nx
  obtain ⟨m,ox⟩ := hs_shift_generated p ((hs_col_points p).mp hom)
  obtain ⟨n,no⟩ := m.toParallel.onto o
  exact (hs_alt_swap p sec m ox no h xa yb).trans
    (hs_alt_swap p sec m ox no (sc_refl Q) rfl rfl).symm

#print axioms hs_alt_quiet
#print axioms hs_alt_read
#print axioms hs_alt_swap
#print axioms hs_alt_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
