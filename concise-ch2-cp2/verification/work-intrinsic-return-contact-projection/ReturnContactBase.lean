import ReturnProjectedTurn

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

/-- Compare only contacts with e. For each transverse reading on this
contact set, one forward turn must align every row giving that reading.
Neither global visibility nor reflection of incidence is supplied. -/
def cpx_base (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  (∀ x y, Q x y → Q y x) ∧ ex_shift Q e o M ∧
  ∃ f D, sx_quiet Q e f ∧ pmv_turn Q D f e ∧ pmv_keep Q e o D ∧
    ∀ x, Q x e → ∃ V : X → X → Prop, ∀ y, Q y e → Same Q f x y →
      ∃ b, pmv_turn Q V y b ∧ Aligned Q e b

theorem cpx_read (h : cpx_base Q e o M) : rdr_base Q e o M := by
  obtain ⟨sym,step,f,D,q,d,r,turn⟩ := h
  obtain ⟨upgrade,keep⟩ := cpx_reflect sym step q d r
  have v := upgrade D f e d
  have test : ∀ x, Q x e → ∃ V, Bridge Q Q V ∧
      ∀ y, Q y e → Same Q f x y → ∃ b, V y b ∧ Aligned Q e b := by
    intro x xe
    obtain ⟨V,t⟩ := turn x xe
    obtain ⟨a,p,_⟩ := t x xe (fun _ _ => Iff.rfl)
    refine ⟨V,upgrade V x a p,?_⟩
    intro y ye same
    obtain ⟨b,w,eb⟩ := t y ye same
    exact ⟨b,w.1,eb⟩
  obtain ⟨loc,proj⟩ := cpx_project (f := f) r test
  exact ⟨sym,step,loc,f,D,q,v,d.1,fun x => cpx_visible (x := x) sym step loc q v d.1 (rg_keep_axis keep).1 proj,keep⟩

/-- The same chart-free base can be recovered with the original
reference, origin candidate and displacement. -/
theorem cpx_restore (h : rdr_base Q e o M) : cpx_base Q e o M := by
  obtain ⟨zero,⟨turn,f,D,q,d,fe,t⟩,g⟩ := rdr_geometry h
  have nf : ¬ Origin Q f := fun z => ex_live_e h.1 h.2.1 ((d.origin fe).mp z)
  have st : co_stage Q e o := ⟨h.1,zero,⟨M,h.2.1⟩,turn,co_axis t⟩
  refine ⟨h.1,h.2.1,f,D,q,pmv_turn_of d fe,pmv_keep_of (rg_saved g st t q d fe),?_⟩
  intro x xe
  obtain ⟨V,v,k⟩ := cpx_turn (f := f) g st t nf q h.2.2.1 x xe
  refine ⟨V,?_⟩
  intro y ye agree
  obtain ⟨b,yb,eb⟩ := k y ye agree
  exact ⟨b,pmv_turn_of v yb,eb⟩

theorem cpx_base_iff : cpx_base Q e o M ↔ rdr_base Q e o M :=
  ⟨fun h => cpx_read h,fun h => cpx_restore h⟩

theorem cpx_marked :
    cpx_base Q e o M ∧ rg_recur Q M ↔ oc_frame Q e o M :=
  (and_congr (cpx_base_iff (Q := Q) (e := e) (o := o) (M := M)) (show rg_recur Q M ↔ rg_recur Q M from Iff.rfl)).trans rdr_marked

#print axioms cpx_base
#print axioms cpx_read
#print axioms cpx_restore
#print axioms cpx_base_iff
#print axioms cpx_marked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
