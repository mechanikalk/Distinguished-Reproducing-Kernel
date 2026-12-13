import NativePolarTransportAdd

/-! The incidence of every dilation of the second point reads the same axial sum of products. The adjoint always enters on the right. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable (p : Spine Q e f o)
include p

theorem pair_grid (g : Grid Q e f x y u) (h : Grid Q e f c d v)
    (cc : Adjoint Q e f c r) (dd : Adjoint Q e f d s) (m : Times Q e f x r l)
    (n : Times Q e f y s t) (sum : Plus Q e f l t w) : Projective.pairing Q e u v w := by
  refine ⟨sum.1,?_⟩
  rintro k z ⟨rk,_,b,D,de,dv,rows⟩
  obtain ⟨_,kk⟩ := adjoint_exists p rk
  obtain ⟨_,_,gb⟩ := p.cover b
  obtain ⟨kc,kd⟩ := p.incidence.products p.moves D de dv h gb
  obtain ⟨_,rk'⟩ := p.product cc.1 kk.1
  obtain ⟨_,sk'⟩ := p.product dd.1 kk.1
  obtain ⟨_,xrk⟩ := p.product g.1 (product_axis rk')
  obtain ⟨_,ysk⟩ := p.product g.2.1 (product_axis sk')
  obtain ⟨_,wk⟩ := p.product sum.1 kk.1
  have add := p.right_dist sum (p.associate m rk' xrk) (p.associate n sk' ysk) wk
  have test := evaluate_form p g gb (kk.product p cc kc rk') (kk.product p dd kd sk') xrk ysk add
  have symm {a b : X} : Q a b ↔ Q b a := ⟨p.symmetric,p.symmetric⟩
  exact symm.trans (((kk.reverse p).at_unit p wk).trans
    (test.symm.trans (symm.trans ((rows u).trans symm))))

theorem pair_unique (a : Projective.pairing Q e x y u) (b : Projective.pairing Q e x y v) :
    u=v := by
  apply p.axis_unique a.1 b.1
  intro t rt
  obtain ⟨_,d,dt⟩ := p.moves.dilations t rt
  obtain ⟨z,dz⟩ := d.total y
  have sc : ProjectiveScale Q e t y z := ⟨rt,_,z,d,dt,dz,fun _ => Iff.rfl⟩
  exact (a.2 _ _ sc).trans (b.2 _ _ sc).symm

theorem pair_value (x y : X) : AxisValue Q e (Projective.pairing Q e x y) := by
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,h⟩ := p.cover y
  obtain ⟨_,cc⟩ := adjoint_exists p h.1
  obtain ⟨_,dd⟩ := adjoint_exists p h.2.1
  obtain ⟨_,m⟩ := p.product g.1 cc.1
  obtain ⟨_,n⟩ := p.product g.2.1 dd.1
  obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis m) (product_axis n)
  have val := pair_grid p g h cc dd m n sum
  exact ⟨_,sum.1,val,fun _ q => pair_unique p q val⟩

theorem pair_hit (g : Projective.pairing Q e x y u) : Q x y ↔ Q e u :=
  (g.2 e y ⟨.inl rfl,Eq,y,identity_dilation Q,rfl,rfl,fun _ => Iff.rfl⟩).symm.trans
    ⟨p.symmetric,p.symmetric⟩

#print axioms pair_grid
#print axioms pair_unique
#print axioms pair_value
#print axioms pair_hit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar
