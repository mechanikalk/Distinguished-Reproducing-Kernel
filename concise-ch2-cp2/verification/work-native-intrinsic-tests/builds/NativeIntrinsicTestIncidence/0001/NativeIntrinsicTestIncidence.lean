import NativeIntrinsicTestConverses

/-! A bridge can vary with the triple. It suffices to compare triples cut out by a common dilation, using incidence alone. -/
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

def IncidenceWitness (Q : X → X → Prop) (e x y z : X) :=
  ∃ D g, Bridge Q Q D ∧ D e g ∧
    (∃ u, D x u ∧ CommonHit Q e x u g) ∧
    (∃ u, D y u ∧ CommonHit Q e y u g) ∧
    (∃ u, D z u ∧ CommonHit Q e z u g)

def IncidenceTriple (A : X → X → X → Prop) (e : X) :=
  ∀ x y z, (Radial (Mutual A) e x ∧ ¬ Origin (Mutual A) x) →
    (Radial (Mutual A) e y ∧ ¬ Origin (Mutual A) y) →
    (Radial (Mutual A) e z ∧ ¬ Origin (Mutual A) z) →
      IncidenceWitness (Mutual A) e x y z

def DilationTriple (Q : X → X → Prop) (e : X) :=
  ∀ x y z, (Radial Q e x ∧ ¬ Origin Q x) →
    (Radial Q e y ∧ ¬ Origin Q y) → (Radial Q e z ∧ ¬ Origin Q z) →
    (∃ L, Dilation Q L ∧ L e x ∧ L y z) → IncidenceWitness Q e x y z

theorem dilation_order (p : Spine Q e f o) (anc : Anchor Q e)
    (t : DilationTriple Q e) : Abelian Q e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact p.incidence.rays.single (p.times_zero_left ry) xy ▸ p.times_zero_right ry
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    exact p.incidence.rays.single (p.times_zero_right rx) xy ▸ p.times_zero_left rx
  obtain ⟨L,dl,lx⟩ := p.moves.dilations x rx
  obtain ⟨_,ly⟩ := dl.total y
  have lz : L y z := p.incidence.rays.single (p.incidence.product p.moves dl lx ry ly) xy ▸ ly
  obtain ⟨D,g,d,de,⟨_,dx,l⟩,⟨u,dy,r⟩,_,dz,k⟩ :=
    t x y z ⟨rx,nx⟩ ⟨ry,ny⟩ ⟨product_axis xy,p.product_nonzero nx ny xy⟩ ⟨L,dl,lx,lz⟩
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

theorem incidence_witness (p : Spine Q e f o) (anc : Anchor Q e) (c : Abelian Q e f)
    (l : Radial Q e x ∧ ¬ Origin Q x) (r : Radial Q e y ∧ ¬ Origin Q y)
    (s : Radial Q e z ∧ ¬ Origin Q z) : IncidenceWitness Q e x y z :=
  ⟨_,e,twin_bridge p ((commute_abelian p).mpr c),twin_pivot p,
    triple_twin p anc l,triple_twin p anc r,triple_twin p anc s⟩

theorem dilation_abelian (p : Spine Q e f o) (anc : Anchor Q e) :
    DilationTriple Q e ↔ Abelian Q e f :=
  ⟨dilation_order p anc,fun c _ _ _ l r s _ => incidence_witness p anc c l r s⟩

theorem incidence_abelian (p : Spine (Mutual A) e f o) (anc : Anchor (Mutual A) e) :
    IncidenceTriple A e ↔ Abelian (Mutual A) e f :=
  ⟨fun t => dilation_order p anc (fun x y z l r s _ => t x y z l r s),
    fun c _ _ _ l r s => incidence_witness p anc c l r s⟩

theorem incidence_triple (g : ReadingTests A e f o) :
    IncidenceTriple A e ↔ TestTriple A e :=
  (incidence_abelian g.geometry.spine g.geometry.anchor).trans
    (triple_abelian g.geometry g.graph).symm

theorem incidence_reversal (g : ReadingTests A e f o) :
    IncidenceTriple A e ↔ ReversibleReading A :=
  (incidence_triple g).trans (triple_reversal g)

theorem dilation_reversal (g : ReadingTests A e f o) :
    DilationTriple (Mutual A) e ↔ ReversibleReading A :=
  (dilation_abelian g.geometry.spine g.geometry.anchor).trans
    (reversal_scalar g.geometry g.graph).symm

theorem dilation_complete :
    ReadingTests A e f o ∧ DilationTriple (Mutual A) e ↔ CompleteReading A e f o :=
  ⟨fun h => ⟨reading_tests_iff.mp h.1,(dilation_reversal h.1).mp h.2⟩,
    fun h => let g := reading_tests_iff.mpr h.1; ⟨g,(dilation_reversal g).mpr h.2⟩⟩

#print axioms IncidenceWitness
#print axioms IncidenceTriple
#print axioms DilationTriple
#print axioms dilation_order
#print axioms incidence_witness
#print axioms dilation_abelian
#print axioms incidence_abelian
#print axioms incidence_triple
#print axioms incidence_reversal
#print axioms dilation_reversal
#print axioms dilation_complete
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
