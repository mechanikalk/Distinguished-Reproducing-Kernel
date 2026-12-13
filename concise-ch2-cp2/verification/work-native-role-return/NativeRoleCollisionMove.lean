import NativeRoleCollisionPanel

/-! The same pair x,y gives a moving loop at every live t. Its two
values are (xy)u and (yx)u with one common nonzero right factor.
Their incidence rows have disjoint support and both have a hit. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

theorem swapped_loop (p : Spine Q e f o) (rt : Radial Q e t) (nt : ¬ Origin Q t)
    (xy : Times Q e f x y a) (yx : Times Q e f y x b) (ne : a≠b) :
    ∃ u w, Times Q e f a u t ∧ Times Q e f b u w ∧ ¬ Origin Q u ∧
      PanelMove Q e f o t e w e ∧ t≠w ∧ ¬ Origin Q w := by
  obtain ⟨rx,ry⟩ := product_axes xy
  have nx : ¬ Origin Q x := by
    intro hz
    obtain rfl := p.pin hz
    exact ne ((p.incidence.rays.single xy (p.times_zero_left ry)).trans
      (p.incidence.rays.single (p.times_zero_right ry) yx))
  have ny : ¬ Origin Q y := by
    intro hz
    obtain rfl := p.pin hz
    exact ne ((p.incidence.rays.single xy (p.times_zero_right rx)).trans
      (p.incidence.rays.single (p.times_zero_left rx) yx))
  obtain ⟨_,_,ni,ai,_,_⟩ := p.two_sided_inverse (product_axis xy) (p.product_nonzero nx ny xy)
  obtain ⟨_,_,_,yj,jy,_⟩ := p.two_sided_inverse ry ny
  obtain ⟨u,iu⟩ := p.product (product_axes ai).2 rt
  have au := p.inverse_undo ai iu
  have nu := p.product_nonzero ni nt iu
  obtain ⟨_,yu⟩ := p.product ry (product_axis iu)
  obtain ⟨w,bw⟩ := p.product (product_axis yx) (product_axis iu)
  have start := panel_trans p (panel_right p (p.unit_right rt))
    (panel_unfold p (commute_reassociate p xy yu au))
  have move := panel_balance p yx (p.inverse_undo jy yu) yj jy
  have finish := panel_trans p (panel_right p bw) (panel_left p (p.unit_right (product_axis bw)))
  exact ⟨u,w,au,bw,nu,panel_trans p start (panel_trans p move finish),
    fun eq => ne (p.cancel_right nu (eq ▸ au) bw),p.product_nonzero (p.product_nonzero ny nx yx) nu bw⟩

theorem collision_target (p : Spine Q e f o) (a : Anchor Q e) (rt : Radial Q e t)
    (nt : ¬ Origin Q t) : ∃ v, Radial Q e v ∧ Q v t := by
  obtain ⟨_,_,_,rv,_,hit⟩ := a
  obtain ⟨_,adj⟩ := adjoint_exists p rt
  obtain ⟨_,rx,m,_⟩ := p.divide_right adj.1 (adj.live p nt) rv
  exact ⟨_,rx,(pair_hit p (line_pair p rx adj m)).mpr (p.symmetric hit)⟩

theorem collision_separated (p : Spine Q e f o) (rt : Radial Q e t) (nt : ¬ Origin Q t)
    (rw : Radial Q e w) (ne : t≠w) (i : X) (hit : Q i t) : ¬ Q i w := by
  rcases (p.pencil rt nt w).mpr rw with h|no
  · exact (ne h).elim
  exact fun k => no ⟨i,p.symmetric hit,p.symmetric k⟩

#print axioms swapped_loop
#print axioms collision_target
#print axioms collision_separated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
