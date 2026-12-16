import SignedColLiteral
import SignedShiftPoint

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

theorem hs_col_read :
    hs_col Q x y z ↔ (Aligned Q x y ∧ Aligned Q x z ∧ Aligned Q y z) ∨
      ∃ t, Q x t ∧ Q y t ∧ Q z t := by
  constructor
  · rintro (⟨xy,xz,yz⟩|hit)
    · exact .inl ⟨rw_line.mp xy,rw_line.mp xz,rw_line.mp yz⟩
    exact .inr hit
  rintro (⟨xy,xz,yz⟩|hit)
  · exact .inl ⟨rw_line.mpr xy,rw_line.mpr xz,rw_line.mpr yz⟩
  exact .inr hit

theorem hs_col_flip (g : hs_col_action Q G) : hs_col_action Q (Reverse G) :=
  ⟨g.2.1,g.1,fun ax by' cz => (g.2.2 ax by' cz).symm⟩

theorem hs_col_chain (g : hs_col_action Q G) (h : hs_col_action Q H) :
    hs_col_action Q (Chain G H) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨y,xy⟩ := g.1 x
    obtain ⟨z,yz⟩ := h.1 y
    exact ⟨z,y,xy,yz⟩
  · intro z
    obtain ⟨y,yz⟩ := h.2.1 z
    obtain ⟨x,xy⟩ := g.2.1 y
    exact ⟨x,y,xy,yz⟩
  rintro _ _ _ _ _ _ ⟨_,xa,au⟩ ⟨_,yb,bv⟩ ⟨_,zc,ct⟩
  exact (g.2.2 xa yb zc).trans (h.2.2 au bv ct)

theorem hs_col_blank (zero : Origin Q o) (x : X) : Aligned Q o x :=
  rw_align (.inr (fun ⟨t,ot,_⟩ => zero t ot))

theorem hs_col_pivot (zero : Origin Q o) : hs_col Q o x y ↔ Aligned Q x y := by
  apply hs_col_read.trans
  refine ⟨?_,fun al => .inl ⟨hs_col_blank zero x,hs_col_blank zero y,al⟩⟩
  rintro (⟨_,_,xy⟩|⟨t,ot,_⟩)
  · exact xy
  exact (zero t ot).elim

theorem hs_col_status (s : hs_local_plane Q e o f R) (x : X) :
    Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨a,_,d,xa,ea⟩ := hs_shift_turn s x
  rcases hs_shift_axis s ea with blank|⟨_,_,p,pa⟩
  · exact .inl ((d.origin xa).mpr blank)
  exact .inr (fun h => (hs_shift_marks s).1 ((sc_origin p pa).mpr ((d.origin xa).mp h)))

theorem hs_col_join (s : hs_local_plane Q e o f R) (ny : ¬ Origin Q y)
    (xy : Aligned Q x y) (yz : Aligned Q y z) : Aligned Q x z := by
  rcases hs_col_status s x with blank|nx
  · exact hs_col_blank blank z
  obtain ⟨_,_,h,u⟩ := hs_shift_orbit s nx ny xy
  exact total_aligned_flip ((h.1.2.2 u z).mpr (total_aligned_flip yz))

theorem hs_col_right (s : hs_local_plane Q e o f R)
    (ka : sx_quiet Q k a) (na : ¬ Origin Q a) (ab : Aligned Q a b) : sx_quiet Q k b := by
  rcases hs_col_status s b with zero|nb
  · exact fun t _ => zero t
  obtain ⟨_,_,p,u⟩ := hs_shift_orbit s na nb ab
  exact oc_quiet s.1 p u ka

theorem hs_col_quiet (s : hs_local_plane Q e o f R) (nk : ¬ Origin Q k)
    (kx : sx_quiet Q k x) (ky : sx_quiet Q k y) : Aligned Q x y := by
  rcases hs_col_status s x with zx|nx
  · exact hs_col_blank zx y
  rcases hs_col_status s y with zy|ny
  · exact total_aligned_flip (hs_col_blank zy x)
  exact hs_shift_silent s nk nx (hs_shift_empty s nx kx) (hs_shift_empty s ny ky)

theorem hs_col_common (s : hs_local_plane Q e o f R)
    (xy : Aligned Q x y) (xz : Aligned Q x z) (yz : Aligned Q y z) :
    ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x ∧ sx_quiet Q k y ∧ sx_quiet Q k z := by
  rcases hs_col_status s x with zx|nx
  · rcases hs_col_status s y with zy|ny
    · obtain ⟨k,nk,kz⟩ := hs_shift_perp s z
      exact ⟨k,nk,fun t _ => zx t,fun t _ => zy t,kz⟩
    obtain ⟨k,nk,ky⟩ := hs_shift_perp s y
    exact ⟨k,nk,fun t _ => zx t,ky,hs_col_right s ky ny yz⟩
  obtain ⟨k,nk,kx⟩ := hs_shift_perp s x
  exact ⟨k,nk,kx,hs_col_right s kx nx xy,hs_col_right s kx nx xz⟩

theorem hs_col_equal (kx : sx_quiet Q k x) (ky : sx_quiet Q k y) : Same Q k x y :=
  fun t r => ⟨fun h => (kx t r h).elim,fun h => (ky t r h).elim⟩

theorem hs_col_silent (kx : sx_quiet Q k x) (xy : Same Q k x y) : sx_quiet Q k y :=
  fun t r h => kx t r ((xy t r).mpr h)

/-- Relation to the earlier directional tests, before assuming
    any symmetry of the triples. -/
theorem hs_col_iff (s : hs_local_plane Q e o f R) :
    hs_col Q x y z ↔ ∃ k, ¬ Origin Q k ∧ Same Q k x y ∧ Same Q k x z := by
  apply hs_col_read.trans
  constructor
  · rintro (⟨xy,xz,yz⟩|⟨t,xt,yt,zt⟩)
    · obtain ⟨k,nk,kx,ky,kz⟩ := hs_col_common s xy xz yz
      exact ⟨k,nk,hs_col_equal kx ky,hs_col_equal kx kz⟩
    exact ⟨t,fun h => h _ (s.1 _ _ xt),rb_shift_meet s.1 xt yt,rb_shift_meet s.1 xt zt⟩
  rintro ⟨k,nk,xy,xz⟩
  rcases hs_shift_test s nk x with ⟨t,r,xt⟩|kx
  · exact .inr ⟨t,xt,(xy t r).mp xt,(xz t r).mp xt⟩
  have ky := hs_col_silent kx xy
  have kz := hs_col_silent kx xz
  exact .inl ⟨hs_col_quiet s nk kx ky,hs_col_quiet s nk kx kz,hs_col_quiet s nk ky kz⟩

#print axioms hs_col_read
#print axioms hs_col_flip
#print axioms hs_col_chain
#print axioms hs_col_blank
#print axioms hs_col_pivot
#print axioms hs_col_status
#print axioms hs_col_join
#print axioms hs_col_right
#print axioms hs_col_quiet
#print axioms hs_col_common
#print axioms hs_col_equal
#print axioms hs_col_silent
#print axioms hs_col_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
