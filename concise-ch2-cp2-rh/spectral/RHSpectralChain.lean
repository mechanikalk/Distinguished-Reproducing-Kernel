import RHSpectralMultiplicity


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
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

/-- There is no nontrivial Jordan chain at any eigenvalue, including
    zero. Pairing (T-c)v=u against u would force its norm to vanish. -/
theorem spectral_chain (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (eig : GramEigen Q e o sign I H Y c u₁)
    (rv : ∀ i, I i → Aligned Q e (u₂ i)) :
    ¬ ∀ i, I i → ∃ b r, am_mul Q e o c (u₂ i) b ∧
      GramRead Q e o sign H Y u₂ (Y i) r ∧ IntrinsicSum Q b (u₁ i) r := by
  intro chain
  obtain ⟨d,diag,pos,⟨_,hi⟩,rc⟩ := spectral_norm w sum eig
  have real := (spectral_eigen w sum ry eig).1
  obtain ⟨x,vu⟩ := index_pair_total w sum rv eig.1
  obtain ⟨y,uv⟩ := index_pair_total w sum eig.1 rv
  obtain ⟨z,cx,_⟩ := am_total w rc x
  obtain ⟨s,cy,_⟩ := am_total w rc y
  have g := an_group w
  obtain ⟨t,add⟩ := g.reversible.toProbeSum.total z d
  let R (i : ι) (a : X) := ∃ b r k, GramRead Q e o sign H Y u₂ (Y i) r ∧
    IntrinsicSum Q b (u₁ i) r ∧ am_star Q e o (u₁ i) k ∧ am_mul Q e o b k a
  have scaled : H R z := by
    unfold IndexPair at vu
    refine bi_sum_scale w sum hi vu cx ?_
    rintro i _ _ hj ⟨k,uk,vk⟩ cr
    obtain ⟨b,r,cb,vr,br⟩ := chain i hj
    exact ⟨b,r,k,vr,br,uk,am_compose w cb vk cr⟩
  have mixed : GramMixed Q e o sign H Y u₂ u₁ t := by
    unfold IndexPair at diag
    unfold GramMixed
    refine index_map sum (bi_sum_add w sum hi scaled diag add) ?_
    rintro i _ hj ⟨_,_,⟨b,r,k,vr,br,uk,bk⟩,⟨_,ul,um⟩,total⟩
    have right := am_move w um am_refl (am_star_congr w ul uk am_refl) am_refl
    obtain ⟨_,_,lift⟩ := spectral_lift w sum ry rv sign
    have rr := spectral_axis w (lift (Y i) (ry i hj) r vr)
    obtain ⟨_,rk,_⟩ := am_total w rr k
    exact ⟨r,k,vr,uk,am_move w rk am_refl am_refl (g.single (ad_right w g br bk right rk) total)⟩
  have adj := spectral_selfadjoint w sum ry eig.1 rv (spectral_eigen_scale w sum eig uv cy) mixed
  have tz := am_star_congr w adj (ac_star_product w real (spectral_inner_swap w sum uv vu) cy cx) am_refl
  exact pos.2 (g.cancel add (g.reversible.toProbeSum.zero (ra_origin w) z).2 tz)

#print axioms spectral_chain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
