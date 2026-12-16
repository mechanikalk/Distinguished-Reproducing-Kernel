import NativeOrbitReturnRow

/-! One diagonal cell at an incidence origin supplies a label for testing all productive replies. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin)
variable {X : Type} {K : X → X → X → Prop}
variable {e f o i j k : X}

def ScaledTest (K : X → X → X → Prop) (e f o : X) :=
  (∃ x, Origin (Links K) x ∧ K x x e) ∧ AxisOrbit K e o ∧ Orient K e ∧ StableSwap K e f

def ScaledReply (K L : X → X → X → Prop) :=
  ∃ e f o, ScaledTest K e f o ∧ Productive K e f o ∧ L=SaturatedRead K e f (JointRead K e f o)

theorem ScaledTest.exact (t : ScaledTest K e f o)
    (r : Agree K (SaturatedRead K e f (JointRead K e f o))) : ReturnsAt K e f o := by
  obtain ⟨⟨x,hx,k⟩,a,v,sw⟩ := t
  obtain ⟨_,_,_,_,p⟩ := (r x x e).mp k
  exact product_reduction.mpr ⟨⟨x,hx⟩,a,v,sw,⟨_,_,_,p⟩,r⟩

theorem ScaledTest.trial (t : ScaledTest K e f o) (d : Datum K i j k) : Trial K e f o := by
  obtain ⟨⟨x,hx,b⟩,a,v,sw⟩ := t
  obtain rfl := (links_tests d).1.geometry.spine.pin hx
  obtain rfl := datum_functional d _ _ _ _ b ((datum_trial d).1 _)
  obtain rfl := a.pin (links_tests d).1.geometry.spine.unit hx
  exact ⟨(datum_trial d).1,hx,a,v,sw⟩

theorem scaled_all : MatchesAll K (ScaledReply K) ↔ WholeComparison K := by
  constructor
  · intro m
    have seed : ∀ L, ScaledReply K L → Populated K :=
      fun _ ⟨_,_,_,⟨⟨_,_,k⟩,_⟩,_⟩ => ⟨_,_,_,k⟩
    obtain ⟨_,_,_,k⟩ := m.live seed
    obtain ⟨_,⟨_,_,_,t,s,rfl⟩,_⟩ := m.member k
    exact datum_full (t.exact (m.same ⟨_,_,_,t,s,rfl⟩)).datum
  intro m
  obtain ⟨_,_,_,t,s⟩ := m.trial
  have d := (m.returns t s).datum
  refine matches_all_of_same ⟨_,_,_,_,⟨⟨_,t.2.1,t.1 _⟩,t.2.2⟩,s,rfl⟩ ?_
  rintro _ ⟨_,_,_,v,g,rfl⟩
  exact (m.returns (v.trial d) g).2

#print axioms ScaledTest
#print axioms ScaledReply
#print axioms ScaledTest.exact
#print axioms ScaledTest.trial
#print axioms scaled_all
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
