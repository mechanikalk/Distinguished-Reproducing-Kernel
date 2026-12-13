import NativeAntipodeNorms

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

variable {d : X}

/- A label shared by two measurements determines both of their components,
even if we observe only the complement of the ordered quotient. -/
theorem shared_ratio (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (g : RowMeasure Q e f o x y q t) (k : A x y r) (l : A u w r) :
    Projective.spread Q e true u w t := by
  obtain ⟨b,c,j,_,_⟩ := h.arithmetic.values u w
  have m := (h.arithmetic.compact _ _ _ _).mp j
  suffices ht : c=t from ⟨b,ht ▸ m⟩
  have ex := measurement_values (A:=A) h g
  have ey := measurement_values (A:=A) h j
  rcases v with z|z
  · obtain rfl := ((ey.1 z _).mp l).symm.trans ((ex.1 z _).mp k)
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,aa⟩ := m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,bb⟩ := (h.arithmetic.compact _ _ _ _).mp g
    have p := h.spine
    have ops := Seed.moves p.incidence p.moves
    have add := p.incidence.projective_plus p.moves
    exact ops.cancel p.origin (ops.commute p.origin ((add _ _ _).mp aa))
      (ops.commute p.origin ((add _ _ _).mp bb))
  exact ((ey.2 z _).mp l).symm.trans ((ex.2 z _).mp k)

/- On orthogonal slots the numerator is the unit. If their label occurs
on the origin row, the ordered denominator is a single diagonal form. -/
theorem origin_denominator (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (g : Projective.pairing Q e x y o) (hx : Projective.form Q e true x x a)
    (hy : Projective.form Q e true y y b) (ab : Times Q e f a b z)
    (k : A x y r) (l : A o w r) : Projective.form Q e true w w z := by
  have p := h.spine
  obtain ⟨q,t,j,_,_⟩ := h.arithmetic.values x y
  have prod := (zero_spread p h.anchor g hx hy ab (t:=t)).mp
    ⟨q,(h.arithmetic.compact _ _ _ _).mp j⟩
  obtain ⟨b',_,gg,_⟩ := form_value p true w w
  have prod' := (base_spread p h.anchor gg).mp (shared_ratio h v j k l)
  have nt : ¬ Origin Q t := by
    intro ht
    obtain rfl := p.pin ht
    exact p.unit ((p.incidence.rays.single prod (p.times_zero_right (product_axis ab))).symm ▸ p.origin)
  exact p.cancel_right nt prod' prod ▸ gg

theorem orthogonal_commute (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (m : SingleMissing A) (g : Projective.pairing Q e x y o)
    (hx : Projective.form Q e true x x a) (hy : Projective.form Q e true y y b)
    (ab : Times Q e f a b z) : Times Q e f b a z := by
  have p := h.spine
  obtain ⟨w,ba⟩ := p.product (product_axes ab).2 (product_axes ab).1
  rcases axis_split p (product_axis ba) (product_axis ab) with eq|ne
  · exact eq ▸ ba
  have adj := (form_hermitian p hx hx).product p (form_hermitian p hy hy) ab ba
  have miss : Flow.Contact A x y := by
    obtain ⟨q,t,j,_,_⟩ := h.arithmetic.values x y
    have val := measurement_values (A:=A) h j
    have label : ∃ r, A x y r := v.elim
      (fun eq => ⟨q,(val.1 eq q).mpr rfl⟩) (fun eq => ⟨t,(val.2 eq t).mpr rfl⟩)
    obtain ⟨r,k⟩ := label
    refine ⟨r,k,⟨x,y,k⟩,o,?_⟩
    intro u l
    have d := origin_denominator h v g hx hy ab k l
    exact ne (adjoint_unique p adj (form_hermitian p d d))
  exact (p.origin e (p.symmetric ((pair_hit p g).mp (((missing_exact h v).mp m x y).mp miss)))).elim

#print axioms shared_ratio
#print axioms origin_denominator
#print axioms orthogonal_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
