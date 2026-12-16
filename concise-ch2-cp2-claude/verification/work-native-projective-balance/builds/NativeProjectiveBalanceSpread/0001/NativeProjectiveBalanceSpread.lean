import NativePairedActionsDual

/-! At zero pairing the compact numerator is the unit. The spread is the reciprocal of the ordered diagonal product. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable (p : Spine Q e f o)
include p

theorem origin_pair (y : X) : Projective.pairing Q e o y o :=
  ⟨zero_axis p.origin,fun _ _ _ => ⟨fun h => (p.origin _ h).elim,fun h => (p.origin _ h).elim⟩⟩

theorem pair_origin (x : X) : Projective.pairing Q e x o o := by
  obtain ⟨_,_,gx⟩ := p.cover x
  have j := adjoint_zero p
  exact pair_grid p gx (p.row_zero (zero_axis p.origin)) j j
    (p.times_zero_right gx.1) (p.times_zero_right gx.2.1)
    ((Seed.moves p.incidence p.moves).plus_zero (zero_axis p.origin) p.origin)

theorem zero_form (g : Projective.pairing Q e x y o) : Projective.form Q e true x y e :=
  ⟨o,g,(p.incidence.projective_plus p.moves _ _ _).mpr
    ((Seed.moves p.incidence p.moves).plus_zero (.inl rfl) p.origin)⟩

theorem origin_form (y : X) : Projective.form Q e true o y e :=
  zero_form p (origin_pair p y)

theorem form_origin (x : X) : Projective.form Q e true x o e :=
  zero_form p (pair_origin p x)

theorem zero_spread (a : Anchor Q e) (g : Projective.pairing Q e x y o)
    (hx : Projective.form Q e true x x u) (hy : Projective.form Q e true y y v)
    (w : Times Q e f u v b) :
    Projective.spread Q e true x y t ↔ Times Q e f b t e := by
  have m := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have one : Radial Q e e := .inl rfl
  have den : Projective.denom Q e true x y b := ⟨u,hx,v,hy,(mul _ _ _).mpr w⟩
  have num := zero_form p g
  have star := adjoint_conjugate p a (adjoint_unit p)
  constructor
  · rintro ⟨_,_,d,_,inv,_,h,_,j,_,prod,out,_⟩
    obtain ⟨_,_,_,single⟩ := denom_value p true x y
    obtain rfl := (single _ d).trans (single _ den).symm
    obtain ⟨_,_,_,only⟩ := form_value p true x y
    obtain rfl := (only _ h).trans (only _ num).symm
    obtain rfl := conjugate_unique p a ((projective_star_iff p).mp j) star
    obtain rfl := p.incidence.rays.single ((mul _ _ _).mp prod) (p.unit_left one)
    have r := (mul _ _ _).mp inv
    have eq := p.incidence.rays.single ((mul _ _ _).mp out) (p.unit_left (product_axes r).2)
    exact eq.symm ▸ r
  · intro r
    have rt := (product_axes r).2
    obtain ⟨q,sum⟩ := m.solve p.origin rt one
    exact ⟨q,b,den,t,(mul _ _ _).mpr r,e,num,e,(projective_star_iff p).mpr star,
      e,(mul _ _ _).mpr (p.unit_left one),(mul _ _ _).mpr (p.unit_left rt),
      (p.incidence.projective_plus p.moves _ _ _).mpr sum⟩

theorem base_spread (a : Anchor Q e) (hx : Projective.form Q e true x x u) :
    Projective.spread Q e true o x t ↔ Times Q e f u t e := by
  obtain ⟨_,ru,_,only⟩ := form_value p true x x
  have radial : Radial Q e u := (only _ hx).symm ▸ ru
  exact zero_spread p a (origin_pair p x) (origin_form p o) hx (p.unit_left radial)

#print axioms origin_pair
#print axioms pair_origin
#print axioms zero_form
#print axioms origin_form
#print axioms form_origin
#print axioms zero_spread
#print axioms base_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
