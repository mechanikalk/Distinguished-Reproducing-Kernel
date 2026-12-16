import ReturnSingleFrame
import ReturnStillWeakRead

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
theorem sgl_weak (fr : sgl_frame Q e o M) : still_weak Q e o M := by
  obtain ⟨sym,m,oe,r,f,D,q,d,fe,_,split⟩ := fr
  obtain ⟨step,loc,proj,_⟩ := sgl_local sym m oe q r split
  have nf : ¬ Origin Q f := fun z => pmx_live sym step ((d.origin fe).mp z)
  refine ⟨sym,step,f,D,q,pmv_turn_of d fe,sgl_distinct sym (ge_off sym nf q) r,?_⟩
  intro x u xu xe
  obtain ⟨a,V,v,xa,ea⟩ := loc x xe
  refine ⟨a,V,pmv_turn_of v xa,ea,?_⟩
  intro fu y w yw ye fw
  have row := proj _ _ _ _ xu yw xe ye fu fw
  obtain ⟨b,yb⟩ := v.left y
  obtain ⟨i,ri,ia⟩ := ea
  have ab := (ir_push_row v xa yb).mp row
  exact ⟨b,pmv_turn_of v yb,i,ri,fun k => (ia k).trans (ab k)⟩

theorem sgl_exact : sgl_frame Q e o M ↔ ent_frame Q e o M :=
  ⟨fun fr => sgl_upgrade fr (still_weak_impossible (sgl_weak fr)),sgl_forward⟩

theorem sgl_derived (fr : sgl_frame Q e o M) :
    Origin Q o ∧ (∀ A, pmx_map Q A → Generation.Parallel Q A) ∧
    (∃ t, ¬ ent_same Q e t t e) ∧ (∃ G, pmv_pair Q G G ∧ Chain G Q e e) := by
  obtain ⟨z,_,p⟩ := still_weak_read (sgl_weak fr)
  exact ⟨z,p,(sgl_exact.mp fr).2.2.2⟩

def sgl_datum (Q : X → X → Prop) :=
  ∃ e o M, sgl_frame Q e o M ∧ ∀ D, pmv_pair Q D D → sgl_row Q e D

theorem sgl_iff : sgl_datum Q ↔ ent_datum Q :=
  ⟨fun ⟨e,o,M,f,t⟩ => ⟨e,o,M,sgl_exact.mp f,t⟩,
    fun ⟨e,o,M,f,t⟩ => ⟨e,o,M,sgl_exact.mpr f,t⟩⟩

theorem sgl_equation {L : X → X → X → Prop} :
    rf_solution Q e K L ↔
      (sgl_datum Q ∧ ∃ o M, sgl_frame Q e o M) ∧
      Agree K (Dual Q e true) ∧ Agree L (Dual Q e false) :=
  ent_equation.trans (and_congr (and_congr sgl_iff.symm
    (exists_congr fun _ => exists_congr fun _ => sgl_exact.symm)) Iff.rfl)

#print axioms sgl_weak
#print axioms sgl_exact
#print axioms sgl_derived
#print axioms sgl_datum
#print axioms sgl_iff
#print axioms sgl_equation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
