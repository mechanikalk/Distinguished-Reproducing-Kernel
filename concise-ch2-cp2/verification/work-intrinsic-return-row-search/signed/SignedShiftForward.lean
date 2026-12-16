import SignedShiftPlane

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

/-- Paired motions act on the line readings without an additive chart. -/
theorem hs_shift_parallel (s : hs_local_plane Q e o f R) (h : sc_pair Q H G) :
    Generation.Parallel Q H := by
  have eq := sx_graph s.1 s.2.1 (hs_shift_marks s).1
  exact parallel_under eq.reverse (sc_link s.1 eq h).parallel

theorem hs_shift_blank (x0 : Origin Q x) (y0 : Origin Q y) : SameRow Q x y :=
  fun t => ⟨fun h => (x0 t h).elim,fun h => (y0 t h).elim⟩

/-- The displaced blank and its image need not be the reference
    points. Move the image onto the axis and then to the reference. -/
theorem hs_shift_target (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (zx : Origin Q x) (xy : M x y) (ny : ¬ Origin Q y) :
    ∃ N, pmx_map Q N ∧ N o e := by
  obtain ⟨a,V,d,ya,ea⟩ := hs_shift_turn s y
  obtain ⟨H,G,h,ea'⟩ := (hs_shift_axis s ea).resolve_left (fun z => ny ((d.origin ya).mpr z))
  obtain ⟨b,bx⟩ := d.left x
  have ob := hs_shift_blank s.2.1 ((d.origin bx).mp zx)
  have step := pmx_join (rs_same Q) (pmx_push d m)
  have last := pmx_of (hs_shift_parallel s (rb_shift_back h))
  exact ⟨_,pmx_join step last,a,⟨b,ob,x,y,bx,ya,xy⟩,ea'⟩

/-- One forward displacement gives all destinations. -/
theorem hs_shift_place (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oe : M o e) (x : X) :
    ∃ T, pmx_map Q T ∧ T o x := by
  obtain ⟨a,V,d,xa,ea⟩ := hs_shift_turn s x
  rcases hs_shift_axis s ea with blank|⟨H,G,h,pa⟩
  · exact ⟨_,rs_same Q,hs_shift_blank s.2.1 ((d.origin xa).mpr blank)⟩
  obtain ⟨u,ou⟩ := d.left o
  have uo := hs_shift_blank ((d.origin ou).mp s.2.1) s.2.1
  have first := pmx_join (rs_same Q) (pmx_join m (pmx_of (hs_shift_parallel s h)))
  exact ⟨_,pmx_push d.flip first,u,a,ou,xa,o,uo,e,oe,pa⟩

/-- A forward map fixing the blank keeps each point on its line.
    This uses the transverse cover at a single rotated direction. -/
theorem hs_shift_radial (s : hs_local_plane Q e o f R)
    (lift : ∀ k, ¬ Origin Q k → Same Q k x o → Same Q k y o) : Aligned Q x y := by
  obtain ⟨a,V,d,xa,ea⟩ := hs_shift_turn s x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun z => (hs_shift_marks s).2.1 ((d.origin kf).mp z)
  have kx := rr_quiet d.flip kf xa ((hs_shift_line s a).mpr ea)
  have ky : sx_quiet Q k y := by
    have same := lift k nk (fun t rt =>
      ⟨fun h => (kx t rt h).elim,fun h => (s.2.1 t h).elim⟩)
    exact fun t rt yt => s.2.1 t ((same t rt).mp yt)
  have eb := (hs_shift_line s b).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases hs_shift_axis s ea with z|⟨_,_,p,pa⟩
  · exact rw_align (.inr (fun ⟨t,at',_⟩ => z t at'))
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

theorem hs_shift_straight (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oo : M o o) (xy : M x y) : Aligned Q x y := by
  exact hs_shift_radial s (fun _ nk => m.2.2 nk xy oo)

/-- Changed rows have no common contact with a fixed row away
    from their own line. No inverse property is used here. -/
theorem hs_shift_spread (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oo : M o o) (xy : M x y) :
    SameRow Q x y ∨ ∀ a b, M a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := hs_shift_straight s m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (s.1 _ _ xt)
  have sm := m.2.2 nt ab xy (rb_shift_meet s.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

/-- Fixing the blank and e is rigid up to rows. -/
theorem hs_shift_rigid (s : hs_local_plane Q e o f R)
    (m : pmx_map Q M) (oo : M o o) (ee : M e e) (xy : M x y) :
    SameRow Q x y := by
  rcases hs_shift_spread s m oo xy with row|off
  · exact row
  have ex := rw_align (off _ _ ee (fun _ => Iff.rfl))
  rcases hs_shift_axis s ex with z|⟨_,_,p,px⟩
  · have ox := hs_shift_blank s.2.1 z
    exact fun k => (ox k).symm.trans (pmx_row s.1 m oo xy ox k)
  apply False.elim
  apply s.2.2.2.2.1
  obtain ⟨b,fb⟩ := m.1 f
  rcases hs_shift_spread s m oo fb with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px f).mpr (rw_align (off _ _ fb fixed)))
  exact rw_align (sep _ _ ee (fun _ => Iff.rfl))

#print axioms hs_shift_parallel
#print axioms hs_shift_blank
#print axioms hs_shift_target
#print axioms hs_shift_place
#print axioms hs_shift_radial
#print axioms hs_shift_straight
#print axioms hs_shift_spread
#print axioms hs_shift_rigid
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
