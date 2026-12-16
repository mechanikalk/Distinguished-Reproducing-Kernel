import ReturnProbeOrbit
import ReturnFrameChoice

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- At any label, a symmetry witnessing the orbital comparison is
an involution on rows. There is no distinguished reference in the test. -/
theorem pc_any (g : cf_seed Q e o M) (x : X) :
    (∃ G a, sc_pair Q G G ∧ G x a ∧ Q x a) ↔ po_unit_row Q x := by
  constructor
  · rintro ⟨G,a,h,xa,hit⟩
    obtain ⟨p,oo⟩ := cf_pair g h
    obtain ⟨b,ab⟩ := p.total a
    have sq := chain_parallel p p
    have fix : Chain G G o o := ⟨o,oo,oo⟩
    have xb : Chain G G x b := ⟨a,xa,ab⟩
    have row := ge_touch (cf_aligned g sq fix xb) hit (g.1 _ _ ((h.2.2 xa ab).mp hit))
    have once : ∀ i j k, G i j → G j k → SameRow Q i k :=
      fun _ j _ ij jk => cf_centred g sq fix (fun h => h _ hit) xb row ⟨j,ij,jk⟩
    rcases cf_sign g h once with fixed|neg
    · exact .inl ((fixed xa x).mpr (g.1 _ _ hit))
    exact .inr ⟨o,(cf_empty g).1,a,neg xa,hit⟩
  rintro (loop|⟨u,z,a,neg,hit⟩)
  · exact ⟨Eq,x,sc_refl Q,rfl,loop⟩
  have eq := ((cf_empty g).2 u).mp z
  subst u
  exact ⟨po_neg Q o,a,(cf_opposite g).1,neg,hit⟩

/-- The orbit test detects all admissible references on their actual
names, once the required separation along that axis is taken into account. -/
theorem pc_eligible (h : cf_datum Q) (x : X) :
    (∃ K L, rf_solution Q x K L) ↔
      DistinctAxis Q x ∧ ∃ G a, sc_pair Q G G ∧ G x a ∧ Q x a := by
  obtain ⟨e,K,s⟩ := cf_solution.mp h
  have r := rf_exist.mpr ⟨e,K,_,s⟩
  obtain ⟨_,_,_,_,f⟩ := h
  have hit := pc_any (cf_unmarked f).2.2.2 x
  constructor
  · rintro ⟨K,L,a⟩
    obtain ⟨d,p,_⟩ := (rf_selection r).mp a
    exact ⟨d,hit.mpr p⟩
  rintro ⟨d,test⟩
  exact ⟨_,_,(rf_selection r).mpr ⟨d,hit.mp test,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩

/-- Even where repeated labels prevent literal use as marks, all
the points passing the comparison lie in a single incidence orbit. -/
theorem pc_orbit (h : cf_datum Q)
    (hx : ∃ G a, sc_pair Q G G ∧ G x a ∧ Q x a) (y : X) :
    (∃ G b, sc_pair Q G G ∧ G y b ∧ Q y b) ↔ ∃ D, Bridge Q Q D ∧ D x y := by
  obtain ⟨e,K,s⟩ := cf_solution.mp h
  have r := po_equivalence.mpr (pj_exist.mp (rf_exist.mpr ⟨e,K,_,s⟩))
  obtain ⟨_,_,_,_,f⟩ := h
  have u := pc_any (cf_unmarked f).2.2.2
  exact (u y).trans ((po_orbit r).2 x y ((u x).mp hx))

/-- The same comparison chooses the marks for the original frame. -/
theorem pc_frame (h : cf_datum Q) (x : X) :
    (∃ o M, cf_frame Q x o M) ↔
      DistinctAxis Q x ∧ ∃ G a, sc_pair Q G G ∧ G x a ∧ Q x a := by
  apply Iff.trans _ (pc_eligible h x)
  constructor
  · intro v
    exact ⟨_,_,cf_equation.mpr ⟨⟨h.1,v⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩⟩
  rintro ⟨_,_,s⟩
  exact (cf_equation.mp s).1.2

#print axioms pc_any
#print axioms pc_eligible
#print axioms pc_orbit
#print axioms pc_frame
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
