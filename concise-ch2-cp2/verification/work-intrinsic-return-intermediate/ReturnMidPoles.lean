import ReturnMidMeasure


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}


/-- A zero in the hyperbolic table reads the positive norm class. -/
theorem mi_hyperbolic (du : Partners K L e f o) (m : LinkedPair K M N) (ea : M e a) :
    mi_contact L o M N ↔ SquareValue (Links K) e f a := by
  have r := datum_returns_at du.1
  have p := r.spine
  have pole (x y : X) : L x y o ↔ Projective.pairing (Links K) e x y e :=
    (sd_pair_dual du x y o).trans (SignedFrame.signed_zero_unit p)
  have prod := p.unit_right (script_sign_linked_read r m ea).1
  constructor
  · rintro ⟨x,y,xy,_,h⟩
    exact mi_norm r m ea xy ((pole x y).mp h) prod
  intro pos
  obtain ⟨x,y,xy,yx,h⟩ := mi_realize r m ea (norm_square_fixed p pos) prod pos
  exact ⟨x,y,xy,yx,(pole x y).mpr h⟩

/-- The compact comparison instead reads the opposite norm class. -/
theorem mi_compact (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ea : M e a) :
    mi_contact K o M N ↔ ∃ b, Plus (Links K) e f a b o ∧ SquareValue (Links K) e f b := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  have ra := (script_sign_linked_read r m ea).1
  have op := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨x,y,xy,_,h⟩
    obtain ⟨t,_,read,_⟩ := pair_value p x y
    have hit := (pair_hit p read).mp ((compact_link r).mp h)
    obtain ⟨v,zero,opp⟩ := (anchor_edge p.incidence p.moves anc read.1).mp hit
    obtain ⟨b,at'⟩ := p.product ra read.1
    have neg := p.left_dist (show Plus (Links K) e f e t o from p.pin zero ▸ opp)
      (p.unit_right ra) at' (p.times_zero_right ra)
    exact ⟨b,neg,mi_norm r m ea xy read at'⟩
  rintro ⟨b,neg,sb⟩
  have fa := norm_fixed_gap p (norm_square_fixed p sb) (adjoint_zero p) (op.commute p.origin neg)
  obtain ⟨t,opp⟩ := op.solve p.origin (.inl rfl) (zero_axis p.origin)
  have rt := (antipode_data p opp).1.1
  obtain ⟨c,ac⟩ := p.product ra rt
  have cb := op.cancel p.origin (p.left_dist opp (p.unit_right ra) ac (p.times_zero_right ra)) neg
  subst c
  obtain ⟨x,y,xy,yx,read⟩ := mi_realize r m ea fa ac sb
  have hit := (anchor_edge p.incidence p.moves anc rt).mpr ⟨_,p.origin,opp⟩
  exact ⟨x,y,xy,yx,(compact_link r).mpr ((pair_hit p read).mpr hit)⟩

theorem mi_exclusive (du : Partners K L e f o) (m : sc_pair (Links K) M N) :
    ¬(mi_contact K o M N ∧ mi_contact L o M N) := by
  have r := datum_returns_at du.1
  have l := mi_lift r m
  obtain ⟨a,ea⟩ := m.1.1 e
  exact fun g => ordered_heat_disjoint r.spine (script_sign_linked_read r l ea).2.1
    ((mi_hyperbolic du l ea).mp g.2) ((mi_compact r l ea).mp g.1)

#print axioms mi_hyperbolic
#print axioms mi_compact
#print axioms mi_exclusive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
