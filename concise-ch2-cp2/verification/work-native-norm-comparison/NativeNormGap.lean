import NativeNormTrace

/-! For self-adjoint k = x + d, distributivity gives k(x + x*) + N(d) = N(k) + N(x).
    Two copies of a live bound on N(d) below N(x) leave a live represented gap. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {Q : X → X → Prop}
variable {e f o k x y d z n a b h r : X}

theorem norm_gap (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
    (hk : Adjoint Q e f k k) (hs : Adjoint Q e f x y) (hd : Adjoint Q e f d z)
    (comp : Plus Q e f x d k) (sq : Times Q e f d z n) (ss : Times Q e f x y a)
    (below : NormBelow Q e f n b) (sb : SquareValue Q e f b) (lb : ¬ Origin Q b)
    (double : Plus Q e f b b h) (le : NormBelow Q e f h a) (tr : Plus Q e f x y r) :
    ∃ u, Times Q e f k r u ∧ SquareValue Q e f u ∧ ¬ Origin Q u := by
  have m := Seed.moves p.incidence p.moves
  obtain ⟨_,yz⟩ := m.sum_exists p.origin hs.1 hd.1
  have dual : Plus Q e f y z k :=
    adjoint_unique p (hs.add p hd comp yz) hk ▸ yz
  obtain ⟨u,kr⟩ := p.product hk.1 tr.1
  obtain ⟨_,kx⟩ := p.product hk.1 hs.radial
  obtain ⟨_,ky⟩ := p.product hk.1 hs.1
  obtain ⟨_,dy⟩ := p.product hd.radial hs.1
  obtain ⟨_,kd⟩ := p.product hk.1 hd.radial
  obtain ⟨_,kk⟩ := p.product hk.1 hk.1
  have uk := p.left_dist tr kx ky kr
  have add := p.right_dist comp ss dy ky
  have err := p.left_dist dual dy sq (c kd)
  have norm := p.left_dist comp kx kd kk
  obtain ⟨_,yn⟩ := m.sum_exists p.origin (product_axis ky) (product_axis sq)
  have da := m.commute p.origin (add_chain p add err yn)
  obtain ⟨_,un⟩ := m.sum_exists p.origin (product_axis kr) (product_axis sq)
  obtain ⟨_,ka⟩ := m.sum_exists p.origin (product_axis kk) (product_axis ss)
  have ka' := p.plus_assoc norm da ka (add_chain p uk yn un) ▸ ka
  have upper := norm_trans p anc le ⟨_,⟨_,_,hk,kk⟩,m.commute p.origin ka'⟩
  obtain ⟨_,sh,he⟩ := upper
  obtain ⟨_,sg,ng⟩ := below
  obtain ⟨_,gb⟩ := m.sum_exists p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mpr ng).2.1 ng.1
  have nd := add_chain p ng gb double
  have sd := square_sum p anc sg sb gb
  have ld := norm_sum_live p sb sg lb (m.commute p.origin gb)
  obtain ⟨_,de⟩ := m.sum_exists p.origin gb.1
    ((p.incidence.projective_plus p.moves _ _ _).mpr he).2.1
  have du := m.cancel p.origin (add_chain p nd de he) (m.commute p.origin un) ▸ de
  exact ⟨u,kr,square_sum p anc sd sh du,norm_sum_live p sd sh ld du⟩

#print axioms norm_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
