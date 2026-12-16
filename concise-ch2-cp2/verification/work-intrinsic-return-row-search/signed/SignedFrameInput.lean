import SignedFrameShift
import SignedReversingTurn
import CoordLiteral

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

open Concise.ContactInput (edgeReturn)

/-- The perpendicular symmetry may use a different representative of
    the transverse direction. Transfer the empty tests along its orbit. -/
theorem hs_frame_cover (w : rw_marked Q e o f M D P)
    (rot : hs_perp_motion Q R) (ge : R a e) (x : X) :
    (∃ t, Radial Q a t ∧ Q x t) ∨ Aligned Q e x := by
  have zero := ra_origin w
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((rot.1.origin ge).mp z)
  rcases rsl_test w na x with hit|quiet
  · exact .inl hit
  have fa := (rsl_reverse_line w a).mp (fun t et => hs_perp_line rot ge (rw_align et))
  obtain ⟨U,V,p,fa'⟩ := rsl_orbit w (rsl_nf w) na fa
  have ox : Same Q a o x := fun t at' =>
    ⟨fun q => (zero t q).elim,fun q => (quiet t at' q).elim⟩
  have s := rsl_read w.1 (rb_shift_back p) fa' ox
  exact .inr ((rs_line w zero x).mp (fun t ft xt => zero t ((s t ft).mpr xt)))

/-- Relative to any recovered chart the same incoming row represents
    the additive opposite, even if the proposed mark has the wrong size. -/
theorem hs_slide_opposite (w : rw_marked Q a b c M D P)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) (no : N n o) : IntrinsicSum Q e n b := by
  obtain ⟨z,zf⟩ := rot.1.right f
  have zn := hs_slide_preimage w.1 rot fe zero slide oe no zf
  exact (ag_rows w am_refl zn am_refl).mp (an_swap w (hs_motion_twice w rot zf fe))

/-- The mark is admissible precisely when it contacts itself or a
    predecessor of the origin. Either test uses just the original Q. -/
theorem hs_slide_level (w : rw_marked Q a b c M D P)
    (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (slide : Slide Q f N) (oe : N o e) :
    rw_at Q e ↔ Q e e ∨ ∃ n, N n o ∧ Q n e := by
  apply Iff.trans ((un_mark_norm w).trans (un_level w))
  constructor
  · rintro (ee|⟨x,ex,xe⟩)
    · exact .inl ee
    obtain ⟨n,no⟩ := slide.toParallel.onto o
    have xn := an_unique w ex (hs_slide_opposite w rot fe zero slide oe no)
    exact .inr ⟨n,no,(xn e).mp xe⟩
  rintro (ee|⟨n,no,ne⟩)
  · exact .inl ee
  exact .inr ⟨n,hs_slide_opposite w rot fe zero slide oe no,ne⟩

/-- Conversely, the marked development supplies all inputs on Q.
    Only this direction invokes the recovered perpendicular motion. -/
theorem hs_frame_supply (w : rw_marked Q e o f M D P) :
    ∃ a R N, hs_frame_input Q e o a R N := by
  have zero := ra_origin w
  obtain ⟨R,rot,_⟩ := hs_perp_exists w
  obtain ⟨a,ae⟩ := rot.1.right e
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((rot.1.origin ae).mp z)
  have same : Same Q a o e := by
    intro t at'
    exact ⟨fun h => (zero t h).elim,fun h =>
      (rot.2 a e ae t (total_aligned_flip (rw_align at')) (w.1 _ _ h)).elim⟩
  obtain ⟨N,slide,oe⟩ := ra_slides w a na o e same
  have grid := w.2.2.2.2.2.2.2
  have level := (hs_slide_level w rot ae zero slide oe).mp ⟨o,f,M,D,P,w⟩
  refine ⟨a,R,N,⟨w.1,zero,level,rot,ae,slide,oe,hs_frame_cover w rot ae,
    fun x _ => rs_turns w zero x⟩,hs_roots_close w.1 ?_⟩
  intro x ex
  rcases grid.2 x ex with xo|⟨H,J,i,_,_,pair,ei,ix,_⟩
  · exact .inl (fun t h => zero t ((xo t).mp h))
  exact .inr ⟨H,J,i,am_exact w pair,ei,ix⟩

/-- Equivalence is on the same binary relation. It does not identify
    individual choices of witnesses in the two presentations. -/
theorem hs_frame_iff : edgeReturn Q ↔ ∃ e o f R N, hs_frame_input Q e o f R N := by
  constructor
  · intro h
    obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp (ce_rows.mp h)
    exact ⟨e,o,hs_frame_supply w⟩
  rintro ⟨e,o,f,R,N,frame⟩
  obtain ⟨M,P,raw⟩ := hs_frame_restore frame
  exact ce_literal.mpr ⟨e,o,f,M,ce_iff.mpr ⟨P,raw⟩⟩

/-- The test identifies exactly those marks supporting a returned pair.
    The auxiliary marking introduced through edgeReturn need not use e. -/
theorem hs_frame_support :
    (∃ o f R N, hs_frame_input Q e o f R N) ↔ ∃ K L, rax_solution Q e K L := by
  apply Iff.trans _ un_support
  constructor
  · rintro ⟨o,f,R,N,frame⟩
    have h := hs_frame_iff.mpr ⟨e,o,f,R,N,frame⟩
    obtain ⟨a,b,c,M,D,P,w⟩ := rw_literal.mp (ce_rows.mp h)
    obtain ⟨_,zero,level,rot,fe,slide,oe,_⟩ := frame.1
    exact (hs_slide_level w rot fe zero slide oe).mpr level
  rintro ⟨o,f,M,D,P,w⟩
  exact ⟨o,hs_frame_supply w⟩

#print axioms hs_frame_cover
#print axioms hs_slide_opposite
#print axioms hs_slide_level
#print axioms hs_frame_supply
#print axioms hs_frame_iff
#print axioms hs_frame_support
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
