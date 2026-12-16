import NativeAntipodeNecessity
import NativeAntipodeCentral
import NativeAntipodePerp
import NativeAntipodeBalance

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

def SymmetricLabels (A : X → X → X → Prop) := ∀ x y z, A x y z → A y x z

/- The label on two perpendicular slots determines their ordered
denominator. Reversing the slots then exchanges just the two factors. -/
theorem symmetric_orthogonal (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (s : SymmetricLabels A) (g : Projective.pairing Q e x y o)
    (hx : Projective.form Q e true x x a) (hy : Projective.form Q e true y y b)
    (ab : Times Q e f a b z) : Times Q e f b a z := by
  have p := h.spine
  obtain ⟨q,t,j,_,_⟩ := h.arithmetic.values x y
  have val := measurement_values (A:=A) h j
  have label : ∃ r, A x y r := v.elim
    (fun eq => ⟨q,(val.1 eq q).mpr rfl⟩) (fun eq => ⟨t,(val.2 eq t).mpr rfl⟩)
  obtain ⟨r,k⟩ := label
  obtain ⟨_,ba⟩ := p.product (product_axes ab).2 (product_axes ab).1
  have g' := square_zero_flip p g
  have fwd := (zero_spread p h.anchor g hx hy ab (t:=t)).mp
    ⟨q,(h.arithmetic.compact _ _ _ _).mp j⟩
  have rev := (zero_spread p h.anchor g' hy hx ba).mp (shared_ratio h v j k (s x y r k))
  have nt : ¬ Origin Q t := by
    intro ht
    obtain rfl := p.pin ht
    exact p.unit ((p.incidence.rays.single fwd (p.times_zero_right (product_axis ab))).symm ▸ p.origin)
  exact p.cancel_right nt rev fwd ▸ ba

theorem symmetric_norms (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (s : SymmetricLabels A) : NormsCommute Q e f := by
  intro a b c d u w z ca cb au bw uw
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨x,xx,_⟩ := perpendicular_square p h.anchor o ⟨a,c,ca,au⟩
  obtain ⟨y,yy,xy⟩ := perpendicular_square p h.anchor x ⟨b,d,cb,bw⟩
  obtain ⟨i,iu⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) xx.1
  obtain ⟨j,jw⟩ := ops.sum_exists p.origin (a:=e) (.inl rfl) yy.1
  have add := p.incidence.projective_plus p.moves
  have hx : Projective.form Q e true x x i := ⟨u,xx,(add _ _ _).mpr iu⟩
  have hy : Projective.form Q e true y y j := ⟨w,yy,(add _ _ _).mpr jw⟩
  obtain ⟨_,ij⟩ := p.product iu.1 jw.1
  have ji := symmetric_orthogonal h v s xy hx hy ij
  obtain ⟨_,wi⟩ := p.product yy.1 iu.1
  have iw := commute_remove_unit p jw ji ij wi
  exact commute_remove_unit p iu iw wi uw

/- Centrality of xx* alone gives x*x = xx* by cancellation. -/
theorem reverse_square (p : Spine Q e f o) (m : NormsCentral Q e f)
    (adj : Adjoint Q e f x y) (sq : Times Q e f x y z) : Times Q e f y x z := by
  rcases p.split adj.radial with hx|nx
  · obtain rfl := p.pin hx
    obtain rfl := p.incidence.rays.single sq (p.times_zero_left adj.1)
    exact p.times_zero_right adj.1
  obtain ⟨_,yx⟩ := p.product adj.1 adj.radial
  obtain ⟨_,zx⟩ := p.product (product_axis sq) adj.radial
  exact cancel_factor p.incidence.rays nx (commute_reassociate p sq yx zx)
    (m adj sq adj.radial zx) ▸ yx

theorem symmetric_measure (h : FactorGeometry Q e f o) (m : NormsCentral Q e f)
    (r : RowMeasure Q e f o x y q t) : RowMeasure Q e f o y x q t := by
  have p := h.spine
  obtain ⟨_,ra,xx,_⟩ := form_value p true x x
  obtain ⟨_,rb,yy,_⟩ := form_value p true y y
  obtain ⟨_,rc,xy,_⟩ := form_value p true x y
  obtain ⟨_,rd,yx,_⟩ := form_value p true y x
  obtain ⟨_,den⟩ := p.product ra rb
  obtain ⟨_,cross⟩ := p.product rc rd
  have rev := reverse_square p m (form_hermitian p xy yx) cross
  have norm : SquareValue Q e f e := ⟨_,_,adjoint_unit p,p.unit_left (.inl rfl)⟩
  obtain ⟨_,pair,sum⟩ := id xx
  obtain ⟨_,_,adj,sq⟩ := square_sum p h.anchor norm (diagonal_square p h.anchor pair)
    ((p.incidence.projective_plus p.moves _ _ _).mp sum)
  exact (measure_balance p h.anchor yy xx yx xy (m adj sq rb den) rev).mpr
    ((measure_balance p h.anchor xx yy xy yx den cross).mp r)

theorem symmetric_iff (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) :
    SymmetricLabels A ↔ NormsCentral Q e f := by
  refine ⟨fun s => norms_central h.spine (symmetric_norms h v s),?_⟩
  intro m x y z r
  rcases v with k|k
  · obtain ⟨t,g⟩ := (k x y z).mp r
    exact (k y x z).mpr ⟨t,symmetric_measure h m g⟩
  obtain ⟨q,g⟩ := (k x y z).mp r
  exact (k y x z).mpr ⟨q,symmetric_measure h m g⟩

#print axioms SymmetricLabels
#print axioms symmetric_orthogonal
#print axioms symmetric_norms
#print axioms reverse_square
#print axioms symmetric_measure
#print axioms symmetric_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
