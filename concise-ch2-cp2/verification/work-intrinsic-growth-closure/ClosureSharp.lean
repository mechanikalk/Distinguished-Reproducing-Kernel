import ClosureTwo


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

/-- An incoming edge and the diagonal at a single anchor suffice.
    A successful linked probe must also occur on an edge and its reverse. -/
def cl_star (K : X → X → X → Prop) (h : X) :=
  ∀ M N, LinkedPair K M N →
    (∃ x u v, K x h u ∧ K h h v ∧ ProbeHit (Links K) M u v) →
      ∃ z s t, K z h s ∧ K h z t ∧ ProbeHit (Links K) M s t

theorem cl_star_iff (r : ReturnsAt K e f o) (nh : ¬ Origin (Links K) h) :
    cl_star K h ↔ cl_full K := by
  constructor
  · rintro test D dil ⟨_,_,_,_,_,_,l,m,hit⟩
    obtain ⟨x,s,t,xh,hh,old⟩ := cl_reduce r nh l m
    obtain ⟨M,N,pair,same⟩ := cl_linked r dil hit
    obtain ⟨z,u,v,zh,hz,new⟩ := test M N pair ⟨x,s,t,xh,hh,(same s t).mpr ((old D dil).mp hit)⟩
    exact ⟨z,h,u,v,zh,hz,(same u v).mp new⟩
  rintro full M N pair ⟨x,u,v,xh,hh,old⟩
  exact cl_every r full nh M N pair ⟨x,h,u,v,xh,hh,old⟩

/-- A single old point always admits a finite extension, including
    a separated representative and its unique bounding label. -/
theorem cl_single (r : ReturnsAt K e f o) (a : X) :
    ∃ T, cl_larger K (fun z => z=a) T := by
  let S := fun z => z=a
  have fs := Release.single a
  obtain ⟨d,aa⟩ := Escape.table_value r a a
  have top : cl_bound K S d := by
    refine ⟨⟨a,rfl,aa⟩,(Range.transport r aa).mpr ?_⟩
    intro z hz
    change z=a at hz
    subst z
    exact Range.reflexive r a
  have seen : Growth.Step K S d := .inr ⟨a,a,rfl,rfl,aa⟩
  obtain ⟨x,xd,dx,fresh⟩ := cl_at r (Temperature.diagonal r aa).2.2 aa aa
    (Release.finite_next r fs)
  let B := fun t => Growth.Step K S t ∨ t=x
  have fb : Batch B := Release.insert x (Release.finite_next r fs)
  have atD (u : X) (hu : cl_emits K S u) : u=d := by
    obtain ⟨i,j,hi,hj,ij⟩ := hu
    change i=a at hi
    change j=a at hj
    subst i
    subst j
    exact datum_functional r.datum _ _ _ _ ij aa
  let F := fun (i : X × X) (z : X) => i=(d,d) ∧ z=x
  refine ⟨B,fb,fun _ h => .inl h,d,top,cl_outside r top,F,?_,?_,?_,?_⟩
  · intro u v hu hv
    exact ⟨x,Prod.ext (atD u hu) (atD v hv),rfl⟩
  · exact fun _ _ _ g h => g.2.trans h.2.symm
  · exact fun _ _ _ _ g h _ => g.1.trans h.1.symm
  intro i w hit
  obtain ⟨ei,ew⟩ := hit
  subst i
  subst w
  have ed : cl_emits K S d := ⟨a,a,rfl,rfl,aa⟩
  exact ⟨ed,ed,.inr rfl,fresh,d,d,.inl seen,.inl seen,xd,dx,fun _ _ => Iff.rfl,
    fun _ => ⟨Iff.rfl,Iff.rfl⟩⟩

/-- Singleton extension and ordinary expansion can coexist with a
    failed two-point test at every live anchor. -/
theorem cl_gap :
    ∃ (X : Type) (K : X → X → X → Prop) (e f o : X),
      ReturnsAt K e f o ∧ Expands K K ∧
      (∀ a, ∃ T, cl_larger K (fun z => z=a) T) ∧ ¬ cl_full K ∧
      ∀ h, ¬ Origin (Links K) h →
        ¬ cl_star K h ∧ ¬ ∀ x, ∃ T, cl_larger K (fun z => z=h ∨ z=x) T := by
  obtain ⟨X,K,e,f,o,_,_,_,_,_,r,ex,_,_,gap⟩ := pp_model_gap
  have fail := fun full => gap ((cl_growth r).mp full)
  refine ⟨X,K,e,f,o,r,ex,cl_single r,fail,?_⟩
  intro h nh
  exact ⟨fun test => fail ((cl_star_iff r nh).mp test),
    fun two => fail ((cl_finite_iff r).mpr ((cl_two_iff r nh).mp two))⟩

#print axioms cl_star
#print axioms cl_star_iff
#print axioms cl_single
#print axioms cl_gap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
