import ReturnEntryFrame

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

/-- Each simultaneous line symmetry must reproduce the entries on
one row. Values are obtained by probing the original incidence. -/
def ent_datum (Q : X → X → Prop) :=
  ∃ e o M, ent_frame Q e o M ∧
    ∀ D, pmv_pair Q D D → ∀ y u v, D e u → D y v → ent_same Q e y u v

theorem ent_mark_return (h : ent_frame Q e o M) :
    pmx_datum Q ↔
    ∀ D, pmv_pair Q D D → ∀ y u v, D e u → D y v → ent_same Q e y u v := by
  obtain ⟨base,r⟩ := ent_marked.mp h
  constructor
  · exact fun ok _ d _ _ _ eu yv => ent_complete ok d eu yv
  intro keep
  apply (ent_sparse base r).mpr
  intro D H d p
  obtain ⟨_,k,ek⟩ := cpx_pairs base
  obtain ⟨a,ea⟩ := p.1.1 e
  obtain ⟨y,ky⟩ := p.2.1.1 k
  obtain ⟨u,eu⟩ := d.1.1 e
  obtain ⟨v,yv⟩ := d.1.1 y
  have hit : Chain H Q e y := ⟨a,ea,p.2.2 ea ky ek⟩
  exact ⟨e,y,u,v,eu,yv,hit,(keep D d y u v eu yv H H p).mp hit⟩

theorem ent_iff : ent_datum Q ↔ pmx_datum Q := by
  constructor
  · rintro ⟨e,o,M,h,keep⟩
    exact (ent_mark_return h).mpr keep
  intro ok
  obtain ⟨e,o,M,b,r,_⟩ := pmx_contact_iff.mp ok
  have h := ent_marked.mpr ⟨b,r⟩
  exact ⟨e,o,M,h,(ent_mark_return h).mp ok⟩

theorem ent_all (ok : ent_datum Q) (p : pmv_pair Q P T)
    (xu : P x u) (yv : T y v) : ent_same Q x y u v :=
  ent_complete (ent_iff.mp ok) p xu yv

theorem ent_solution : ent_datum Q ↔ ∃ e K, rf_solution Q e K (cs_face_other K) :=
  ent_iff.trans pmx_solution

theorem ent_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      (ent_datum Q ∧ ∃ o M, ent_frame Q e o M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) := by
  apply cpx_equation.trans
  apply and_congr _ Iff.rfl
  apply and_congr (ent_iff.trans pmx_contact_iff).symm
  exact ⟨fun ⟨o,M,g⟩ => ⟨o,M,ent_marked.mpr g⟩,fun ⟨o,M,g⟩ => ⟨o,M,ent_marked.mp g⟩⟩

#print axioms ent_datum
#print axioms ent_mark_return
#print axioms ent_iff
#print axioms ent_all
#print axioms ent_solution
#print axioms ent_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
