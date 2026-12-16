import ReturnPureStepRead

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

/-- Paired scales through the captured contact reach every nonzero
    point of the reference line. On that line the row pins the point. -/
theorem pure_step_axis (s : Start Q e f o) : pj_axis Q e o := by
  have p := s.1.spine
  obtain ⟨_,c,_,_,_,ce⟩ := s.from_contact
  intro a ra
  rcases p.split ra with z|n
  · exact .inl (p.pin z)
  obtain ⟨M,N,m,r,mo,no,u,v⟩ := Relational.scale_pair p ⟨c,p.symmetric ce⟩ ra n
  have mh : LineMotion Q M := ⟨m.total,m.onto,total_aligned p m mo⟩
  have nh : LineMotion Q N := ⟨r.total,r.onto,total_aligned p r no⟩
  exact .inr ⟨⟨M,N,⟨mh,nh,fun h k => v _ _ _ _ h k⟩,u⟩,
    fun _ row => p.axis ra (fun t => (row t).symm)⟩

/-- At the displacement into the blank row, every paired motion sends
    the two endpoints to an opposite pair. Their diagonal tests agree. -/
theorem pure_step_opposite (s : Start Q e f o)
    (neg : Plus Q e f e a o) : ent_same Q e e a a := by
  have p := s.1.spine
  have sym : ∀ x y, Q x y → Q y x := fun _ _ => p.symmetric
  have reachable : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a := by
    intro a ra
    rcases pure_step_axis s a ra with z|⟨⟨_,_,m,u⟩,_⟩
    · exact .inl z
    exact .inr ⟨_,_,pmv_of m,u⟩
  have outside := ge_off sym p.upright
    (show sx_quiet Q e f from fun t r h => p.origin t ((p.high t r).mpr h))
  have en := (p.incidence.projective_plus p.moves _ _ _).mpr neg
  intro H J m
  have h := pmv_reflect sym reachable outside m
  have step {b c} (eb : H e b) (ac : H a c) : Q b e ↔ Q c a := by
    have ba := sc_product p h eb en.2.1 ac
    have rb := (product_axes ba).1
    have bc := p.left_dist neg (p.unit_right rb) ba (p.times_zero_right rb)
    exact (negate_bridge p).edge ((p.incidence.projective_plus p.moves _ _ _).mpr bc).2.2.2 en.2.2.2
  constructor
  · rintro ⟨b,eb,be⟩
    obtain ⟨_,ac⟩ := h.1.1 a
    exact ⟨_,ac,(step eb ac).mp be⟩
  rintro ⟨c,ac,ca⟩
  obtain ⟨_,eb⟩ := h.1.1 e
  exact ⟨_,eb,(step eb ac).mpr ca⟩

/-- The first coordinate of the shifted point either admits a radial
    contact or vanishes. In the latter case its second coordinate
    separates the transverse case from the blank-row displacement. -/
theorem pure_step (s : Start Q e f o) :
    sgl_step Q e f (IntrinsicSum Q e) := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨ee,ef⟩ := slot_axes p (p.incidence.axis p.origin re)
  intro x u xu
  obtain ⟨a,b,w⟩ := p.cover x
  obtain ⟨xe,xf⟩ := slot_axes p w
  obtain ⟨c,add⟩ := g.sum_exists p.origin re w.1
  rcases p.split add.1 with z|n
  · obtain rfl := p.pin z
    have ae := (anchor_edge p.incidence p.moves s.from_contact w.1).mpr ⟨_,p.origin,add⟩
    refine .inr ⟨(pair_hit p xe).mpr ae,?_⟩
    rcases p.split w.2.1 with h|m
    · obtain rfl := p.pin h
      obtain rfl := p.axis w.1 (p.labels w (p.row_zero w.1))
      exact .inl ⟨w.1,pure_step_opposite s add⟩
    have uf := add_first p xu ef xf (g.commute p.origin (g.plus_zero w.2.1 p.origin))
    obtain ⟨t,rt,ut⟩ := pure_step_hit s uf m
    obtain ⟨_,_,br,xy,ry⟩ := p.orbits.transitive x
    exact .inr ⟨t,_,_,rt,ut,br,xy,ry⟩
  exact .inl (pure_step_hit s (add_first p xu ee xe add) n)

#print axioms pure_step_axis
#print axioms pure_step_opposite
#print axioms pure_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
