import ReturnCentralNorms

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

/-- In any frame choose one entry whose transpose is distinguishable.
Test that entry under simultaneous motions, and test only transpose
symmetry of transported diagonal entries on the marked ray. -/
theorem zcn_equation (fr : ent_frame Q e o M) (asym : ¬ ent_same Q x y y x) :
    ent_datum Q ↔
      (∀ A, pmv_pair Q A A → ∀ u v, A x u → A y v → ent_same Q x y u v) ∧
      ∀ A B, pmv_pair Q A B → ∀ w u v, Radial Q e w →
        A w u → B w v → ent_same Q u v v u := by
  obtain ⟨h,r⟩ := ent_marked.mp fr
  constructor
  · intro ok
    refine ⟨fun _ m _ _ a b => ent_all ok m a b,?_⟩
    intro A B m w u v _ a b
    have wuv := ent_all ok m a b
    exact ent_equiv.2.2 _ _ _ _ _ _ (ent_equiv.2.1 _ _ _ _ wuv) (ent_flip h wuv)
  rintro ⟨keep,sym⟩
  obtain ⟨D,N,_,s,g⟩ := ent_origin fr
  have result : uc_process (ProbeHit Q D) e o N := by
    apply zcn_join g (x:=x) (y:=y) (fun k => asym ((ent_twist h s g).mp k))
    · intro A p u v xu yv
      exact (ent_twist h s g).mpr (keep A (pmv_of ((phl_pair h.1 s g).mpr p)) u v xu yv)
    intro A B p w u v rw wu wv
    exact (ent_twist h s g).mpr (sym A B (pmv_of ((phl_pair h.1 s g).mpr p))
      w u v ((lm_twist_ray h.1 s).mp rw) wu wv)
  have frame := cpx_marked.mp ⟨h,r⟩
  have tested := (uc_before h.1 s g).mpr result
  exact ent_iff.mpr (pmx_exact.mpr ⟨(rdr_products frame).mpr ((oc_products frame).mpr tested),
    e,o,M,cpx_read h,r⟩)

/-- Every frame supplies the entry needed for the joint test. -/
theorem zcn_datum : ent_datum Q ↔
    ∃ e o M t, ent_frame Q e o M ∧ ¬ ent_same Q e t t e ∧
      (∀ A, pmv_pair Q A A → ∀ u v, A e u → A t v → ent_same Q e t u v) ∧
      ∀ A B, pmv_pair Q A B → ∀ w u v, Radial Q e w →
        A w u → B w v → ent_same Q u v v u := by
  constructor
  · intro ok
    obtain ⟨e,o,M,fr,keep⟩ := ok
    obtain ⟨t,ne⟩ := fr.2.2.2.1
    exact ⟨e,o,M,t,fr,ne,(zcn_equation fr ne).mp ⟨e,o,M,fr,keep⟩⟩
  rintro ⟨e,o,M,t,fr,ne,test⟩
  exact (zcn_equation fr ne).mpr test

/-- Once a distinguished asymmetric entry returns under every paired
motion, transpose symmetry on the images of ray diagonals is the
remaining condition for full return. -/
theorem zcn_single (fr : ent_frame Q e o M) (asym : ¬ ent_same Q x y y x)
    (keep : ∀ A B, pmv_pair Q A B → ∀ u v, A x u → B y v → ent_same Q x y u v) :
    ent_datum Q ↔
      ∀ A B, pmv_pair Q A B → ∀ w u v, Radial Q e w →
        A w u → B w v → ent_same Q u v v u :=
  ⟨fun ok => ((zcn_equation fr asym).mp ok).2,
    fun sym => (zcn_equation fr asym).mpr ⟨fun A => keep A A,sym⟩⟩
#print axioms zcn_equation
#print axioms zcn_datum
#print axioms zcn_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

