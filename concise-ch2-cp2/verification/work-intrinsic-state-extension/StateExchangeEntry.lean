import StateExchangeColumn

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


/-- Repeated observation supplies the single-image condition,
    even before a return has been constructed. -/
theorem se_axis (g : OrbitEquation K e f o) (rep : lg_repeat K e o) :
    pp_axis K e o := by
  intro a al
  rcases rep a al with eq|⟨z,h⟩
  · exact .inl eq
  obtain ⟨M,N,m,ez,za⟩ := (h a).mpr rfl
  have k := linked_join m m
  have ea : Chain M M e a := ⟨z,ez,za⟩
  refine .inr ⟨_,_,k,fun y => ⟨?_,?_⟩⟩
  · rintro ⟨x,row,xy⟩
    apply (h y).mp
    apply lg_replace g m ez za
    intro t
    obtain ⟨v,vt⟩ := k.2.1.2.1 t
    exact (k.link ea vt).symm.trans ((row v).trans (k.link xy vt))
  rintro rfl
  exact ⟨_,fun _ => Iff.rfl,ea⟩

/-- With growth stated by repeated observations, one incident edge
    suffices. No paired exchange or prescribed second mark is tested. -/
theorem se_repeat :
    ((∃ f, OrbitEquation K e f o) ∧ lg_repeat K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∃ x, Links K e x)) ↔ ∃ i, pp_input K e i o := by
  constructor
  · rintro ⟨⟨f,g⟩,rep,near,many,edge⟩
    obtain ⟨i,r⟩ := se_exact.mp ⟨⟨f,g⟩,se_axis g rep,near,many,edge⟩
    exact ⟨i,pp_exact.mpr ⟨r,(lg_history r).mp rep⟩⟩
  rintro ⟨i,d⟩
  obtain ⟨r,h⟩ := pp_exact.mp d
  obtain ⟨g,_,n,many,edge⟩ := se_exact.mpr ⟨i,r⟩
  exact ⟨g,(lg_history r).mpr h,n,many,edge⟩

theorem se_full :
    ((∃ f, OrbitEquation K e f o) ∧ lg_repeat K e o ∧ lg_near K e ∧
      (∃ a b : X, a≠b) ∧ (∀ x, ∃ z, K x e z)) ↔ ∃ i, pp_input K e i o := by
  constructor
  · rintro ⟨⟨f,g⟩,rep,near,many,col⟩
    obtain ⟨i,r⟩ := se_column.mp ⟨⟨f,g⟩,se_axis g rep,near,many,col⟩
    exact ⟨i,pp_exact.mpr ⟨r,(lg_history r).mp rep⟩⟩
  rintro ⟨i,d⟩
  obtain ⟨r,h⟩ := pp_exact.mp d
  obtain ⟨g,_,n,many,col⟩ := se_column.mpr ⟨i,r⟩
  exact ⟨g,(lg_history r).mpr h,n,many,col⟩

theorem se_datum :
    cl_datum K ↔ (∃ a b : X, a≠b) ∧ ∃ e o, (∃ f, OrbitEquation K e f o) ∧
      lg_repeat K e o ∧ lg_near K e ∧ (∃ x, Links K e x) := by
  constructor
  · intro d
    obtain ⟨e,i,o,r⟩ := cl_unmarked.mp d
    obtain ⟨g,rep,near,many,edge⟩ := se_repeat.mpr ⟨i,r⟩
    exact ⟨many,e,o,g,rep,near,edge⟩
  rintro ⟨many,e,o,g,rep,near,edge⟩
  obtain ⟨i,r⟩ := se_repeat.mp ⟨g,rep,near,many,edge⟩
  exact cl_unmarked.mpr ⟨e,i,o,r⟩

/-- The column and edge versions both admit the singleton if
    the distinct-point test is deleted. -/
theorem se_singleton :
    let K := fun (_ _ _ : Unit) => True
    OrbitEquation K () () () ∧ lg_repeat K () () ∧ lg_near K () ∧
      (∀ x, ∃ z, K x () z) ∧ (∃ x, Links K () x) ∧ ¬ cl_datum K := by
  intro K
  obtain ⟨none,col,g,rep,near,_⟩ := lg_trivial
  exact ⟨g,rep,near,col,⟨(),.inl ⟨(),(),True.intro,fun _ => True.intro⟩⟩,
    fun d => none (se_datum.mp d).1⟩

/-- A single proper incident pair supplies both nontriviality
    and the first positive observation. -/
theorem se_proper :
    cl_datum K ↔ ∃ e f o, OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧
      ∃ x, Links K e x ∧ e≠x := by
  constructor
  · intro d
    obtain ⟨e,i,o,input⟩ := cl_unmarked.mp d
    obtain ⟨r,h⟩ := pp_exact.mp input
    obtain ⟨x,ex,_⟩ := px_contact r
    refine ⟨e,i,o,r.2,(lg_history r).mpr h,fun z _ => r.rawOrient z,x,ex,?_⟩
    intro eq
    subst x
    exact (Temperature.diagonal r ((compact_link r).mpr ex)).2.2 r.spine.origin
  rintro ⟨e,f,o,g,rep,near,x,ex,ne⟩
  exact se_datum.mpr ⟨⟨e,x,ne⟩,e,o,⟨f,g⟩,rep,near,x,ex⟩

/-- Omitting all positive occupancy tests still excludes the negation
    of the recovered datum. No double-negation elimination is used. -/
theorem se_possible (g : OrbitEquation K e f o) (rep : lg_repeat K e o)
    (near : lg_near K e) (many : ∃ a b : X, a≠b) : ¬¬ cl_datum K := by
  intro no
  exact se_active g (se_axis g rep) many (fun x ex =>
    no (se_datum.mpr ⟨many,e,o,⟨f,g⟩,rep,near,x,ex⟩))

#print axioms se_axis
#print axioms se_repeat
#print axioms se_full
#print axioms se_datum
#print axioms se_singleton
#print axioms se_proper
#print axioms se_possible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
