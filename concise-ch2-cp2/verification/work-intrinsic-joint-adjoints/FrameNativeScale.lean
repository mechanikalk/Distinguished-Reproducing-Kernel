import FrameNativePole

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- Moving one input along a ray multiplies the crossed entry by
    its scalar and the reversed entry by the adjoint scalar. -/
theorem signed_scaled_pair (p : Spine Q e f o) (ab : Abelian Q e f)
    (sc : ProjectiveScale Q e i x u) (ij : Adjoint Q e f i j)
    (xx : Projective.pairing Q e x x n)
    (iv : Times Q e f i n v) (jw : Times Q e f j n w) :
    Projective.pairing Q e u x v ∧ Projective.pairing Q e x u w := by
  have ux := scale_pairing_left p sc xx iv
  obtain ⟨_,_,xu,_⟩ := pair_value p x u
  have adj := ij.product p (pair_hermitian p xx xx) iv (ab jw)
  exact ⟨ux,adjoint_unique p (pair_hermitian p ux xu) adj ▸ xu⟩

/-- On a nonzero input the same pole tests the multiplier of the ray.
    No diagonal condition is used in this step. -/
theorem signed_scale_pole (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (sc : ProjectiveScale (Links K) e i x u) (ij : Adjoint (Links K) e f i j)
    (pos : K u x a) (neg : Dual (Links K) e false u x b) :
    Dual (Links K) e false a b o ↔ Plus (Links K) e f i j o := by
  obtain ⟨p,_,ab,_⟩ := geometry law
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  have nn := (diagonal_live p xx).mp nx
  obtain ⟨_,iv⟩ := p.product ij.radial xx.1
  obtain ⟨_,jw⟩ := p.product ij.1 xx.1
  obtain ⟨ux,xu⟩ := signed_scaled_pair p ab sc ij xx iv jw
  refine (signed_nested_pole law pos neg ux xu).trans ?_
  constructor
  · intro z
    obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ij.radial ij.1
    obtain ⟨_,prod⟩ := p.product s.1 xx.1
    obtain rfl := (Seed.moves p.incidence p.moves).single p.origin
      (p.right_dist s iv jw prod) z
    exact p.cancel_right nn prod (p.times_zero_left xx.1) ▸ s
  exact fun h => p.right_dist h iv jw (p.times_zero_left xx.1)

/-- One old diagonal comparison measures the two-sided norm of any
    scalar acting on its ray. No skew identity is used here. -/
theorem signed_scale_diagonal (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (sc : ProjectiveScale (Links K) e i x u) (ij : Adjoint (Links K) e f i j)
    (old : K x x d) :
    K u u d ↔ Times (Links K) e f i j e := by
  obtain ⟨p,_,ab,_⟩ := geometry law
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  have nn := (diagonal_live p xx).mp nx
  obtain ⟨_,iv⟩ := p.product ij.radial xx.1
  obtain ⟨_,jw⟩ := p.product ij.1 xx.1
  have xu := (signed_scaled_pair p ab sc ij xx iv jw).2
  obtain ⟨_,iw⟩ := p.product ij.radial xu.1
  have uu := scale_pairing_left p sc xu iw
  constructor
  · intro same
    obtain ⟨_,prod⟩ := p.product ij.radial ij.1
    obtain rfl := read_self law same old uu uu xx xx
    exact p.cancel_right nn (p.associate prod jw iw) (p.unit_left xx.1) ▸ prod
  intro prod
  have eq := p.incidence.rays.single (p.associate prod jw iw) (p.unit_left xx.1)
  exact Range.copy_entry law old xx (eq ▸ uu)

/-- The two observations together identify exactly the axial outputs
    emitted by a reversed pair with incident labels. -/
theorem signed_scale_selection (law : ReturnsAt K e f o) (nx : ¬ Origin (Links K) x)
    (sc : ProjectiveScale (Links K) e i x u)
    (pos : K u x a) (neg : Dual (Links K) e false u x b) (old : K x x d) :
    (Dual (Links K) e false a b o ∧ K u u d) ↔ PhaseImage (Links K) e i := by
  obtain ⟨p,anc,_⟩ := geometry law
  obtain ⟨_,ij⟩ := adjoint_exists p sc.1
  refine Iff.trans ?_ (phase_image_iff p anc).symm
  have pole := signed_scale_pole law nx sc ij pos neg
  have diag := signed_scale_diagonal law nx sc ij old
  constructor
  · exact fun h => ⟨_,ij,diag.mp h.2,pole.mp h.1⟩
  rintro ⟨_,adj,prod,z⟩
  obtain rfl := adjoint_unique p adj ij
  exact ⟨pole.mpr z,diag.mpr prod⟩

#print axioms signed_scaled_pair
#print axioms signed_scale_pole
#print axioms signed_scale_diagonal
#print axioms signed_scale_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
