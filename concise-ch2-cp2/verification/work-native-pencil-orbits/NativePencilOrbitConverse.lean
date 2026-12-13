import NativePencilOrbitConversePlane

/-! Whole-table symmetries suffice for the two orbit requirements of the incidence spine. Their implication uses no totality or calibration test on the table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
open Seed Direction Generation Continuity
open NativeIncidencePlane (Origin Radial Grid Same Corner)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f i x y z w o a b : X}
variable {K : X → X → X → Prop}

structure TableOrbits (K : X → X → X → Prop) (e f : X) : Prop where
  swap : ∃ S, TableAction K S ∧ S e f ∧ S f e ∧
    ∀ {k x}, Corner (TableEdges K) e f k → Radial (TableEdges K) k x → S x x
  reach : ∀ x, ∃ S y, TableAction K S ∧ S x y ∧ Radial (TableEdges K) e y ∧
    ∀ z, S z y → ¬ x≠z

theorem TableOrbits.exchange (h : TableOrbits K e f) : ExchangeAxes (TableEdges K) e f := by
  obtain ⟨_,act,rest⟩ := h.swap
  exact ⟨_,table_bridge act,rest⟩

theorem TableOrbits.homogeneous (h : TableOrbits K e f) : Homogeneous (TableEdges K) e := by
  intro x
  obtain ⟨_,_,act,rest⟩ := h.reach x
  exact ⟨_,_,table_bridge act,rest⟩

theorem table_orbits (m : Mobile (TableEdges K) e f i) (b : Bool)
    (a : Agree K (Dual (TableEdges K) e b)) : TableOrbits K e f := by
  have p := m.panel
  refine ⟨⟨_,action_of_pair p b a (switch_action p),switch_data p⟩,?_⟩
  intro x
  obtain ⟨u,S,ru,act,sx⟩ := row_to_axis p (mobile_iff.mp m).2 x
  have d := bridge_of_pair p act
  exact ⟨S,u,action_of_pair p b a act,sx,ru,fun _ sz => m.thin (d.flip.same_row sx sz)⟩

theorem table_orbits_of_dual (m : Mobile Q e f i) (b : Bool)
    (a : Agree K (Dual Q e b)) : TableOrbits K e f := by
  have eq : Equivalent Q (TableEdges K) :=
    fun x y => (m.panel.table_edges b x y).trans (a.table x y).symm
  exact table_orbits (m.transfer eq) b (fun x y z => (a x y z).trans (eq.dual e b x y z))

theorem table_orbits_iff (p : ReciprocalPanel (TableEdges K) e f i) (b : Bool)
    (a : Agree K (Dual (TableEdges K) e b)) :
    TableOrbits K e f ↔ Homogeneous (TableEdges K) e :=
  ⟨TableOrbits.homogeneous,fun h => table_orbits
    (mobile_iff.mpr ⟨geometric_iff.mpr p,(transitive_iff p).mp h.transitive⟩) b a⟩

structure TableSpine (K : X → X → X → Prop) (e f o : X) : Prop where
  origin : Origin (TableEdges K) o
  pin : ∀ {x}, Origin (TableEdges K) x → x=o
  unit : ¬ Origin (TableEdges K) e
  low : ∀ x, Radial (TableEdges K) e x ↔ Same (TableEdges K) f o x
  pencil : ∀ {a}, Radial (TableEdges K) e a → ¬ Origin (TableEdges K) a →
    ∀ x, Radial (TableEdges K) a x ↔ Radial (TableEdges K) e x
  reverse : ∀ {a x}, Radial (TableEdges K) e a → TableEdges K a x → TableEdges K x a
  motions : TableOrbits K e f
  center : CenterSlides (TableEdges K) e f o
  scale : ParallelOrbit (TableEdges K) e

theorem TableSpine.spine (t : TableSpine K e f o) : Spine (TableEdges K) e f o :=
  ⟨t.origin,t.pin,t.unit,t.low,t.pencil,t.reverse,t.motions.exchange,t.motions.homogeneous,
   t.center,t.scale⟩

theorem table_spine_iff :
    TableSpine K e f o ↔ Spine (TableEdges K) e f o ∧ TableOrbits K e f := by
  refine ⟨fun t => ⟨t.spine,t.motions⟩,?_⟩
  rintro ⟨s,h⟩
  exact ⟨s.origin,s.pin,s.unit,s.low,s.pencil,s.reverse,h,s.center,s.scale⟩

theorem raw_spine (h : Direction.Raw K) : ∃ e f o, TableSpine K e f o := by
  obtain ⟨e,f,_,b,m,_,_,a⟩ := h.output
  obtain ⟨o,ho⟩ := m.tests.origin
  exact ⟨e,f,o,table_spine_iff.mpr
    ⟨spine_of_panel m.panel ho m.homogeneous,table_orbits m b a⟩⟩

theorem spine_of_raw (h : Direction.Raw K) :
    ∃ e f o, Spine (TableEdges K) e f o ∧ TableOrbits K e f := by
  obtain ⟨e,f,o,t⟩ := raw_spine h
  exact ⟨e,f,o,t.spine,t.motions⟩

#print axioms TableOrbits
#print axioms TableOrbits.exchange
#print axioms TableOrbits.homogeneous
#print axioms table_orbits
#print axioms table_orbits_of_dual
#print axioms table_orbits_iff
#print axioms TableSpine
#print axioms TableSpine.spine
#print axioms table_spine_iff
#print axioms raw_spine
#print axioms spine_of_raw
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane
