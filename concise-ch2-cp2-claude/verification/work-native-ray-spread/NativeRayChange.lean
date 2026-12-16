import NativeRayBase

/-! Changing the representative on a live ray multiplies the Gram cross
    product and denominator by the same scalar norm. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z s t : X}

theorem ray_change (p : Spine Q e f o) (c : Abelian Q e f)
    (r : RayReading Q e x y s t) (nz : ¬ Origin Q z) (xz : Aligned Q x z) :
    RayReading Q e z y s t := by
  obtain ⟨_,rad,row⟩ := xz
  obtain ⟨b,rb,_,_,d,q,l,w⟩ := radial_scale p (ray_live p r).1 rad
  have sc : ProjectiveScale Q e b x z := ⟨rb,_,_,d,q,l,fun k => (w k).trans (row k)⟩
  obtain ⟨_,ad⟩ := adjoint_exists p sc.1
  obtain ⟨_,nn⟩ := p.product sc.1 ad.1
  obtain ⟨_,_,_,_,_,_,xx,yy,xy,yx,ab,live,jl,td,ts⟩ := r
  have mul := p.incidence.projective_times p.moves
  have den := (mul _ _ _).mp ab
  have cross := (mul _ _ _).mp jl
  obtain ⟨_,ax⟩ := p.product sc.1 xx.1
  obtain ⟨_,xa⟩ := p.product xx.1 ad.1
  obtain ⟨_,_,rev,_⟩ := pair_value p x z
  have zx := scale_pairing_left p sc xx ax
  obtain rfl := adjoint_unique p (pair_hermitian p zx rev)
    (ad.product p (pair_hermitian p xx xx) ax xa)
  obtain ⟨_,na⟩ := p.product (product_axis nn) xx.1
  have zz := scale_pairing_left p sc rev (mul_chain p nn (c xa) na)
  obtain ⟨_,nj⟩ := p.product sc.1 xy.1
  obtain ⟨_,ln⟩ := p.product yx.1 ad.1
  have zy := scale_pairing_left p sc xy nj
  obtain ⟨_,_,yz,_⟩ := pair_value p y z
  have adj := pair_hermitian p xy yx
  obtain rfl := adjoint_unique p (pair_hermitian p zy yz) (ad.product p adj nj ln)
  obtain ⟨_,nd⟩ := p.product (product_axis nn) (product_axis den)
  obtain ⟨_,nh⟩ := p.product (product_axis nn) (product_axis cross)
  have den' := p.associate na den nd
  have cross' := square_combine p (unit_central c) adj nn cross nj ln nh
  exact (ray_balance p zz yy zy yz den' cross').mpr
    ⟨p.product_nonzero ((diagonal_live p zz).mp nz) (live_factors p ab live).2 den',
      mul_chain p ((mul _ _ _).mp td) (c nd) (c nh),
      (p.incidence.projective_plus p.moves _ _ _).mp ts⟩

#print axioms ray_change
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
