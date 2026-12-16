import ReturnUnitCentralSpread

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
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- The two matched scalings coincide. A single occupied row touching
    the reference determines the second scaling from the first. -/
theorem mg_central_unit (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (h : mg_central_contacts Q M) (ea : M e a) :
    (∃ b, Adjoint Q e f a b ∧ Times Q e f a b e) ∧
    ∀ {x y}, M x y → ProjectiveScale Q e a x y := by
  have p := s.1.spine
  have ra := mg_central_axis p c (.inl rfl) ea
  obtain ⟨_,k,_,_,_,ke⟩ := s.from_contact
  obtain ⟨_,mk⟩ := all k
  have na : ¬ Origin Q a := fun z => z _ (h ea mk (p.symmetric ke))
  obtain ⟨b,d⟩ := pure_axis_pair s ra na
  have r := RightScale.axis p (p.unit_left ra)
  obtain ⟨_,dk⟩ := d.1.1 k
  have row := mg_central_match s all c h d ea r (fun z => z _ ke) mk dk
  obtain ⟨i,ei⟩ := d.2.1.1 e
  have ab := mg_central_neighbor s all c h d mk dk row ke ea ei
  obtain ⟨_,_,_,_,_,m,_⟩ := id ei
  have rb := (product_axes m).2
  have eb := RightScale.axis p (p.unit_left rb)
  have eq := p.axis rb (fun t => (ab t).trans
    (sc_row (sc_swap (fun _ _ => p.symmetric) d) ei eb t))
  subst b
  have g : Bridge Q Q (RightScale Q e f a) := ⟨d.1.1,d.1.2.1,fun l t => d.2.2 l t⟩
  constructor
  · obtain ⟨u,adj⟩ := adjoint_exists p ra
    obtain ⟨v,t⟩ := p.product ra adj.1
    have eq := pair_unique p (line_pair p ra adj t) (image_norm p s.from_contact g r)
    exact ⟨u,adj,eq ▸ t⟩
  intro x y m
  rcases point_origin_split p x with z|n
  · obtain rfl := p.pin z
    obtain rfl := mg_central_origin s c m
    exact ev_scaled_axis p (p.times_zero_right ra)
  obtain ⟨_,u⟩ := d.1.1 x
  have same := mg_central_match s all c h d ea r n m u
  exact pj_row (pure_axis_scale s u) (fun t => (same t).symm)

theorem mg_central_right (s : Start Q e f o) (sc : ProjectiveScale Q e a x y) :
    RightScale Q e f a x y := by
  have p := s.1.spine
  obtain ⟨_,_,g⟩ := p.cover x
  obtain ⟨_,_,m,n,t⟩ := scaled_axes p g sc
  exact ⟨_,_,_,_,g,cx_ab s m,cx_ab s n,t⟩

/-- On total relations commuting with the pairing isometries,
    forward contact preservation is exactly scalar action of unit norm.
    Involutivity is not required. -/
theorem mg_central_norm_iff (s : Start Q e f o) (all : ∀ x, ∃ y, M x y) :
    mg_central Q e M ∧ mg_central_contacts Q M ↔
    ∃ a b, Adjoint Q e f a b ∧ Times Q e f a b e ∧
      ∀ {x y}, M x y → ProjectiveScale Q e a x y := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨a,ea⟩ := all e
    obtain ⟨⟨b,adj,t⟩,m⟩ := mg_central_unit s all c h ea
    exact ⟨a,b,adj,t,m⟩
  rintro ⟨a,b,adj,t,m⟩
  have g := ix_pair_bridge s (right_pairing s.1.spine adj t)
  exact ⟨mg_central_of_scale s.1.spine m,
    fun l r => (g.edge (mg_central_right s (m l)) (mg_central_right s (m r))).mp⟩

/-- Contacts suffice for probe pullback and exact preservation of
    every pairing, even if the only initial hypothesis on M beyond
    equivariance was the forward contact test and totality. -/
theorem mg_central_preserves (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (h : mg_central_contacts Q M) :
    ev_pull Q M ∧ Transport (Projective.pairing Q e) (SaturateRows Q M) := by
  have p := s.1.spine
  obtain ⟨a,b,adj,t,m⟩ := (mg_central_norm_iff s all).mp ⟨c,h⟩
  have g := right_pairing p adj t
  have eq {x y} : SaturateRows Q M x y ↔ RightScale Q e f a x y := by
    constructor
    · rintro ⟨z,b,row⟩
      exact mg_central_right s (pj_row (m b) row)
    intro r
    obtain ⟨_,n⟩ := all x
    exact ⟨_,n,pj_same p (m n) (pure_axis_scale s r)⟩
  exact ⟨mg_central_pull s all (product_axes t).1 m,
    fun x => (g.1 x).imp (fun _ => eq.mpr),
    fun y => (g.2.1 y).imp (fun _ => eq.mpr),
    fun a b => g.2.2 (eq.mp a) (eq.mp b)⟩

#print axioms mg_central_unit
#print axioms mg_central_right
#print axioms mg_central_norm_iff
#print axioms mg_central_preserves
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
