import BinaryReturnZero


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

local notation "L" => Links K

/-- The inverse image of the silent point is constructed from
    the unit slide. Its comparison produces the silent point as
    label, creating an actual incidence in the recovered graph. -/
theorem br_hit (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (q : br_weak K e f o) :
    ∃ x, Partner K e x ∧ K x e o ∧ L x e := by
  obtain ⟨M,sl,oe⟩ := q.1.2.2
  obtain ⟨x,xo⟩ := sl.onto o
  have px := br_minus q sl oe xo
  have rad : Radial L e x := by
    right
    rintro ⟨a,ea,xa⟩
    obtain ⟨_,fi,r⟩ := q.2.2.2.2 _ _ ea
    have u := ob_slide fi sl
    rcases (r.spine.predecessor u oe xo).1 with eq|n
    · subst x
      exact (lg_miss r u oe xo).2 (lg_predecessor r u oe xo)
    exact n ⟨a,ea,xa⟩
  obtain ⟨a,b,z,k⟩ := ob_active (part e)
  obtain ⟨_,_,h,t,_,tick,stop,_,path⟩ := (g a b z).mp k
  have zero := br_track q g miss tick stop path
  have hit := (g x e o).mpr ⟨br_axes g (part x),br_axes g (part e),h,t,o,tick,stop,
    ⟨x,M,rad,fun _ _ _ => Iff.rfl,sl,oe,xo⟩,zero⟩
  exact ⟨x,px,hit,.inl ⟨o,e,hit,br_unit g part q.2.2.1⟩⟩

theorem br_return (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    ∃ i, Partner K f i ∧ ReturnsAt K e i o := by
  have q := br_begin g part miss one test
  obtain ⟨_,_,_,edge⟩ := br_hit g part miss q
  exact q.2.2.2.2 _ _ edge

theorem br_motion (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (one : rl_once L e o) (test : rl_patch L e f) : ¬ K e e e ↔ br_change L := by
  constructor
  · intro miss
    obtain ⟨_,_,r⟩ := br_return g part miss one test
    exact br_change_of r
  intro move
  obtain ⟨_,_,r⟩ := br_ordinary g part move one test
  exact ob_missed r

theorem br_double (m : rl_pair Q M N) : rl_pair Q (Chain M M) (Chain N N) := by
  have join {T} (h : LineMotion Q T) : LineMotion Q (Chain T T) := by
    refine ⟨?_,?_,fun ⟨_,r,s⟩ k => (h.2.2 r k).trans (h.2.2 s k)⟩
    · intro x
      obtain ⟨a,r⟩ := h.1 x
      obtain ⟨_,s⟩ := h.1 a
      exact ⟨_,_,r,s⟩
    intro y
    obtain ⟨a,s⟩ := h.2.1 y
    obtain ⟨_,r⟩ := h.2.1 a
    exact ⟨_,_,r,s⟩
  refine ⟨join m.1,join m.2.1,?_⟩
  rintro _ _ _ _ ⟨_,r,u⟩ ⟨_,s,v⟩
  exact ⟨fun D d => ((m.2.2 r s).1 D d).trans ((m.2.2 u v).1 D d),
    fun D d => ((m.2.2 r s).2 D d).trans ((m.2.2 u v).2 D d)⟩

theorem br_once (rep : rl_round L e o) : rl_once L e o := by
  intro a ra
  rcases rep a ra with eq|⟨z,p⟩
  · exact .inl eq
  obtain ⟨M,N,m,ez,za⟩ := (p a).mpr rfl
  have dbl := br_double m
  have ea : Chain M M e a := ⟨z,ez,za⟩
  refine .inr ⟨_,_,dbl,fun b => ⟨?_,?_⟩⟩
  · rintro ⟨c,ec,row⟩
    have same : SameRow L a b := by
      intro t
      obtain ⟨i,it⟩ := dbl.2.1.2.1 t
      exact (pr_edge (dbl.2.2 ea it).1).symm.trans ((pr_edge (dbl.2.2 ec it).1).trans (row t))
    exact (p b).mp ⟨_,_,rl_more m,⟨_,ez,fun _ => Iff.rfl⟩,_,za,same⟩
  rintro rfl
  exact ⟨_,ea,fun _ => Iff.rfl⟩

#print axioms br_hit
#print axioms br_return
#print axioms br_motion
#print axioms br_double
#print axioms br_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
