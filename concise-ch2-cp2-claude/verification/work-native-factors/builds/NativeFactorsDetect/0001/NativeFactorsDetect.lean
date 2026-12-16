import NativeRechartDual

/-! One occupied contact row suffices to test equality of two pairing rows.
Scaling the second argument handles nonzero readings. Translation handles the kernel. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem contact_pair_value (p : Spine Q e f o) (xs : Q x s)
    (h : ∀ t, Q x t → ∀ b, Projective.pairing Q e y t b → Projective.pairing Q e z t b)
    (yt : Projective.pairing Q e y t b) (zt : Projective.pairing Q e z t c) : b=c := by
  obtain ⟨j,rj,xj,_⟩ := pair_value p x s
  have hit := (pair_hit p xj).mp xs
  obtain ⟨a,ra,xt,_⟩ := pair_value p x t
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    obtain ⟨u,su⟩ := sum_full p s t
    have m := Seed.moves p.incidence p.moves
    have xu := (pair_hit p (add_second p su xj xt (m.plus_zero rj p.origin))).mpr hit
    obtain ⟨d,rd,ys,_⟩ := pair_value p y s
    obtain ⟨_,db⟩ := m.sum_exists p.origin rd yt.1
    obtain ⟨_,dc⟩ := m.sum_exists p.origin rd zt.1
    have eq := pair_unique p (h u xu _ (add_second p su ys yt db))
      (add_second p su (h s xs d ys) zt dc)
    exact m.cancel p.origin (eq ▸ db) dc
  obtain ⟨k,rk,ak,_⟩ := p.divide_left ra na rj
  have nk : ¬ Origin Q k := by
    intro zero
    obtain rfl := p.pin zero
    exact p.origin _ ((p.incidence.rays.single ak (p.times_zero_right ra)) ▸ p.symmetric hit)
  obtain ⟨_,adj⟩ := adjoint_exists p rk
  obtain ⟨_,m,mo,me⟩ := p.normalize adj.1 (adj.live p nk)
  obtain ⟨u,mt⟩ := m.total t
  have xu := (pair_hit p (pair_right p m mo me (adj.reverse p) mt xt ak)).mpr hit
  obtain ⟨_,bk⟩ := p.product yt.1 rk
  obtain ⟨_,ck⟩ := p.product zt.1 rk
  have eq := pair_unique p (h u xu _ (pair_right p m mo me (adj.reverse p) mt yt bk))
    (pair_right p m mo me (adj.reverse p) mt zt ck)
  exact p.cancel_right nk (eq ▸ bk) ck

theorem detect_contact (p : Spine Q e f o) (a : Anchor Q e) (nx : ¬ Origin Q x)
    (h : ∀ t, Q x t → ∀ b, Projective.pairing Q e y t b → Projective.pairing Q e z t b) :
    SameRow Q y z := by
  obtain ⟨_,_,_,rk,_,hit⟩ := a
  obtain ⟨s,xs⟩ := row_probe_value p nx rk
  have edge := (pair_hit p xs).mpr (p.symmetric hit)
  intro t
  obtain ⟨_,_,yt,_⟩ := pair_value p y t
  obtain ⟨_,_,zt,_⟩ := pair_value p z t
  obtain rfl := contact_pair_value p edge h yt zt
  exact (pair_hit p yt).trans (pair_hit p zt).symm

#print axioms contact_pair_value
#print axioms detect_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
