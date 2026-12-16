import NativeRayBase

/-! Adding the first direction to the second leaves the Gram determinant
unchanged. The proof expands both products using the incidence operations
and transports the same additive gap through the two sums. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)

variable {X : Type} {Q : X → X → Prop} {e f o x y z a b d j l m n u v h k w : X}

theorem ray_shear (p : Spine Q e f o) (c : Abelian Q e f) (sum : IntrinsicSum Q x z y)
    (xx : Projective.pairing Q e x x a) (yy : Projective.pairing Q e y y b)
    (zz : Projective.pairing Q e z z d) (xy : Projective.pairing Q e x y j)
    (yx : Projective.pairing Q e y x l) (xz : Projective.pairing Q e x z m)
    (zx : Projective.pairing Q e z x n) (ab : Times Q e f a b u) (ad : Times Q e f a d v)
    (jl : Times Q e f j l h) (mn : Times Q e f m n k) (gap : Plus Q e f k w v) :
    Plus Q e f h w u := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,am⟩ := ops.sum_exists p.origin xx.1 xz.1
  obtain ⟨_,an⟩ := ops.sum_exists p.origin xx.1 zx.1
  obtain ⟨_,nd⟩ := ops.sum_exists p.origin zx.1 zz.1
  obtain rfl := pair_unique p (add_second p sum xx xz am) xy
  obtain rfl := pair_unique p (add_first p sum xx zx an) yx
  have zy := add_second p sum zx zz nd
  obtain ⟨_,jr⟩ := ops.sum_exists p.origin xy.1 zy.1
  obtain rfl := pair_unique p (add_first p sum xy zy jr) yy
  obtain ⟨_,aj⟩ := p.product xx.1 xy.1
  obtain ⟨_,az⟩ := p.product xx.1 zx.1
  obtain ⟨_,jn⟩ := p.product xy.1 zx.1
  obtain ⟨_,ar⟩ := p.product xx.1 zy.1
  have split := p.right_dist am az mn jn
  have diag := p.left_dist nd az ad ar
  have cross := p.left_dist an (c aj) jn jl
  have total := p.left_dist jr aj ar ab
  have inner := add_chain p (ops.commute p.origin gap) (ops.commute p.origin split)
    (ops.commute p.origin diag)
  exact ops.commute p.origin (add_chain p inner (ops.commute p.origin cross)
    (ops.commute p.origin total))

#print axioms ray_shear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
