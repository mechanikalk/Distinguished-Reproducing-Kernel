import SignedRayReturn
import ReturnArithmeticSlides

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

/-- The points with empty readings on a live line all lie on the
    same direction as any live point with empty readings there. -/
theorem hs_ray_quiet (w : rw_marked Q i o d M D P)
    (nf : ¬ Origin Q f) (ne : ¬ Origin Q e)
    (qe : sx_quiet Q f e) (qx : sx_quiet Q f x) : Aligned Q e x := by
  have zero := ra_origin w
  obtain ⟨a,V,g,fa,ia⟩ := rs_turns w zero f
  obtain ⟨b,eb⟩ := g.left e
  obtain ⟨c,xc⟩ := g.left x
  have na := fun h : Origin Q a => nf ((g.origin fa).mpr h)
  have nb := fun h : Origin Q b => ne ((g.origin eb).mpr h)
  obtain ⟨H,G,h,ai⟩ := af_orbit w na (pmx_live w.1 (ra_step w)) (total_aligned_flip ia)
  have line {y : X} (quiet : sx_quiet Q a y) : Aligned Q d y := by
    have oy : Same Q a o y := fun t at' =>
      ⟨fun q => (zero t q).elim,fun q => (quiet t at' q).elim⟩
    have test := rsl_read w.1 h ai oy
    exact (rsl_reverse_line w y).mp (fun t it yt => zero t ((test t it).mpr yt))
  obtain ⟨A,B,p,db⟩ :=
    af_orbit w (rsl_nf w) nb (line (rr_quiet g fa eb qe))
  exact (ir_aligned g eb xc).mpr (un_along p.1 db (line (rr_quiet g fa xc qx)))

/-- Every point can be moved onto the line through e. Move both
    directions to the chart axis and reverse the second bridge. -/
theorem hs_ray_turn (w : rw_marked Q i o d M D P)
    (ne : ¬ Origin Q e) (x : X) :
    ∃ a V, Bridge Q Q V ∧ V x a ∧ Aligned Q e a := by
  obtain ⟨b,U,h,eb,ib⟩ := rs_turns w (ra_origin w) e
  obtain ⟨c,V,g,xc,ic⟩ := rs_turns w (ra_origin w) x
  obtain ⟨a,ac⟩ := h.right c
  have nb := fun z : Origin Q b => ne ((h.origin eb).mpr z)
  obtain ⟨A,B,p,ib'⟩ := af_orbit w (pmx_live w.1 (ra_step w)) nb ib
  exact ⟨a,_,bridge_chain g h.flip,⟨c,xc,ac⟩,
    (ir_aligned h eb ac).mpr (un_along p.1 ib' ic)⟩

/-- The original tables recover the frame for any live direction,
    any perpendicular symmetry and any blank representative. -/
theorem hs_ray_supply (s : rax_solution Q i K L) (ne : ¬ Origin Q e)
    (zero : Origin Q o) (rot : hs_perp_motion Q R) (fe : R f e) :
    ∃ N, hs_ray_frame Q e o f R N ∧ ¬ Aligned Q e f := by
  obtain ⟨a,d,M,D,P,w⟩ := (rax_recover.mp s).1
  have nf : ¬ Origin Q f := fun h => ne ((rot.1.origin fe).mp h)
  have quiet : sx_quiet Q f e := fun t ft et =>
    rot.2 f e fe t (total_aligned_flip (rw_align ft)) (w.1 _ _ et)
  have same : Same Q f o e := fun t ft =>
    ⟨fun h => (zero t h).elim,fun h => (quiet t ft h).elim⟩
  obtain ⟨N,slide,oe⟩ := ra_slides w f nf o e same
  have frame : hs_ray_frame Q e o f R N := by
    refine ⟨w.1,zero,rot,fe,slide,oe,?_,fun x _ => hs_ray_turn w ne x,hs_orbit_all s e ne⟩
    intro x
    rcases rsl_test w nf x with hit|silent
    · exact .inl hit
    exact .inr (hs_ray_quiet w nf ne quiet silent)
  exact ⟨N,frame,(hs_ray_transverse frame).mp (hs_ray_back s).1⟩

/-- Recover precisely the permissible starting directions. This
    classification allows e to have any nonzero length. -/
theorem hs_ray_every :
    (∃ o f R N, hs_ray_frame Q e o f R N ∧ ¬ Aligned Q e f) ↔
    (∃ i K L, rax_solution Q i K L) ∧ ¬ Origin Q e := by
  constructor
  · rintro ⟨o,f,R,N,frame,off⟩
    obtain ⟨k,_,ke⟩ := (hs_ray_contact frame).mp ((hs_ray_transverse frame).mpr off)
    exact ⟨(hs_ray_iff frame).mpr off,fun z => z k (frame.1 _ _ ke)⟩
  rintro ⟨⟨i,K,L,s⟩,ne⟩
  obtain ⟨o,d,M,D,P,w⟩ := (rax_recover.mp s).1
  obtain ⟨R,rot,_⟩ := hs_perp_exists w
  obtain ⟨f,fe⟩ := rot.1.right e
  exact ⟨o,f,R,hs_ray_supply s ne (ra_origin w) rot fe⟩

#print axioms hs_ray_quiet
#print axioms hs_ray_turn
#print axioms hs_ray_supply
#print axioms hs_ray_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
