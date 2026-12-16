import NativeIntrinsicTestTransport
import NativeIntrinsicTestMutual

/-! One transport per triple suffices to compare the two orders of a product. The witness need not agree with those for other triples. -/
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

def TestTriple (A : X → X → X → Prop) (e : X) :=
  ∀ x y z, (Radial (Mutual A) e x ∧ ¬ Origin (Mutual A) x) →
    (Radial (Mutual A) e y ∧ ¬ Origin (Mutual A) y) →
    (Radial (Mutual A) e z ∧ ¬ Origin (Mutual A) z) →
      ∃ D g, Transport A D ∧ D e g ∧
        (∃ u, D x u ∧ CommonHit (Mutual A) e x u g) ∧
        (∃ u, D y u ∧ CommonHit (Mutual A) e y u g) ∧
        (∃ u, D z u ∧ CommonHit (Mutual A) e z u g)

theorem triple_adjoint (p : Spine Q e f o) (rx : Radial Q e x)
    (hit : CommonHit Q e x u g) (val : Projective.pairing Q e u g a) :
    Adjoint Q e f x a :=
  pair_hermitian p (p.unit_pair rx) ((probe_pair p (common_probes p hit) a).mpr val)

theorem triple_order (p : Spine (Mutual A) e f o) (anc : Anchor (Mutual A) e)
    (t : TestTriple A e) : Abelian (Mutual A) e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact p.incidence.rays.single (p.times_zero_left ry) xy ▸ p.times_zero_right ry
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    exact p.incidence.rays.single (p.times_zero_right rx) xy ▸ p.times_zero_left rx
  obtain ⟨D,g,j,de,⟨_,dx,l⟩,⟨u,dy,r⟩,_,dz,k⟩ :=
    t x y z ⟨rx,nx⟩ ⟨ry,ny⟩ ⟨product_axis xy,p.product_nonzero nx ny xy⟩
  have d := mutual_bridge j
  obtain ⟨M,m,mo,mx⟩ := p.normalize rx nx
  have s := transport_parallel d m
  have so : Transported D M o o := ⟨_,_,p.bridge_pin d,mo,p.bridge_pin d⟩
  obtain ⟨_,se⟩ := s.total e
  have ra := p.parallel_axis s so (.inl rfl) se
  have xa := triple_adjoint p rx l (pair_left p s so se ⟨_,_,de,mx,dx⟩
    (image_norm p anc d de) (p.unit_right ra))
  obtain ⟨_,_,b,_⟩ := pair_value p u g
  have yb := triple_adjoint p ry r b
  obtain ⟨_,ab⟩ := p.product ra b.1
  have zc := triple_adjoint p (product_axis xy) k
    (pair_left p s so se ⟨_,_,dy,p.parallel_at m mo mx xy,dz⟩ b ab)
  obtain ⟨_,yx⟩ := p.product ry rx
  exact adjoint_unique p ((xa.reverse p).product p (yb.reverse p) ab yx) (zc.reverse p) ▸ yx

theorem triple_twin (p : Spine Q e f o) (anc : Anchor Q e)
    (live : Radial Q e x ∧ ¬ Origin Q x) :
    ∃ u, Twin Q e f x u ∧ CommonHit Q e x u e := by
  obtain ⟨u,r⟩ := twin_total p x
  have adj := r.axis p live.1
  refine ⟨u,r,(probe_cases p anc (probe_adjoint p adj)).resolve_right ?_⟩
  rintro ⟨_,none⟩
  apply adj.live p live.2
  intro t hit
  obtain ⟨_,rt,h⟩ := p.read t
  have k := (h _ adj.1).mpr (p.symmetric hit)
  obtain ⟨_,d,de⟩ := p.moves.dilations _ rt
  exact none _ d ⟨_,de,p.symmetric k⟩

theorem triple_abelian (h : FactorGeometry (Mutual A) e f o)
    (v : RowGraph (Mutual A) e f o A) :
    TestTriple A e ↔ Abelian (Mutual A) e f := by
  refine ⟨triple_order h.spine h.anchor,?_⟩
  intro c x y z l r s
  have p := h.spine
  have t : Crosses (Projective.form (Mutual A) e true) (Twin (Mutual A) e f) := by
    refine ⟨twin_total p,?_,fun u w => twin_form_flip p c u w true⟩
    intro x
    obtain ⟨_,g⟩ := twin_total p x
    exact ⟨_,g.reverse p⟩
  exact ⟨_,e,reversed_to_reading h v c t,twin_pivot p,triple_twin p h.anchor l,
    triple_twin p h.anchor r,triple_twin p h.anchor s⟩

#print axioms TestTriple
#print axioms triple_adjoint
#print axioms triple_order
#print axioms triple_twin
#print axioms triple_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
