import ReturnExtRead
import ReturnExtSample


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

variable {U V : X → X → Prop}
variable {S : X → Prop} {W : (X → X → Prop) → X → X → Prop}

/-- An image of the mark lies on the radial axis by the identity-frame test. -/
theorem ex_axis (zero : Origin Q o) (ne : ¬ Origin Q e)
    (h : ex_readout Q e o W) (m : sc_pair Q M N) (ea : M e a) :
    ∃ U V D z b, sc_pair Q U V ∧ sc_pair Q D D ∧ U e z ∧ V b z ∧ W D b a := by
  have na := fun z => ne ((sc_origin m ea).mpr z)
  obtain ⟨k,rk,row⟩ := (m.1.2.2 ea e).mp (show Aligned Q e e from
    ⟨e,.inl rfl,fun _ => Iff.rfl⟩)
  rcases h k rk with eq|⟨U,V,D,u,d,all⟩
  · subst k
    exact (na (fun y ay => zero y ((row y).mpr ay))).elim
  have ident := all _ _ (sc_refl Q)
  obtain ⟨_,z,b,v,rfl,ez,bz,bv,vr⟩ := (ident k).mp rfl
  have ka : k=a := (ident a).mpr
    ⟨e,z,b,v,rfl,ez,bz,bv,fun i => (vr i).trans (row i)⟩
  have kv : k=v := (ident v).mpr ⟨e,z,b,v,rfl,ez,bz,bv,fun _ => Iff.rfl⟩
  exact ⟨U,V,D,z,b,u,d,ez,bz,(kv.symm.trans ka) ▸ bv⟩

/-- A meeting at the common angular return gives two equal
    common steps. No iteration count is part of the input. -/
theorem ex_force (g : ir_base Q e o) (run : sc_run Q e S W)
    (atE : S e) (ret : ∀ x, S x → Aligned Q e x) (h : ex_readout Q e o W) :
    ex_sample Q (fun D => ∃ T, sc_pair Q T T ∧ D = Chain T T) := by
  obtain ⟨sym,zero,sh,turn,_⟩ := g
  have ne := sc_live sym sh
  have s := sx_graph sym zero ne
  have ax := sc_run_axis sym s zero ne (sc_first Q e) (ex_initial sym run h)
  have step := sc_step sym zero sh (sc_position s turn) ax
  obtain ⟨f,nf,ef⟩ := sx_live ne ⟨_,sc_layer run,atE,ret⟩
  obtain ⟨fe,off⟩ := sx_reverse sym zero step ef nf
  intro M N m
  obtain ⟨a,ea⟩ := m.1.1 e
  obtain ⟨U,V,D,z,b,u,d,ez,bz,ba⟩ := ex_axis zero ne h m ea
  obtain ⟨C,c,_,sq⟩ := ex_parity run ne nf ef fe (fun sf => off (ret _ sf)) d
  exact ⟨e,a,U,V,_,z,b,ne,ea,u,⟨C,c,rfl⟩,ez,bz,(sq b a).mp ba⟩

#print axioms ex_axis
#print axioms ex_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
