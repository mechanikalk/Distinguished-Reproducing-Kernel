import OrderedSteps
import AxisSites

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {D M N : X → X → Prop}

open ReversalAxis

/-- On any live row, the scalar acting on it is unique. Equality
    of observations suffices, allowing distinct endpoint labels. -/
theorem ordered_scale_unique (p : Spine Q e f o) (nx : ¬ Origin Q x)
    (sy : ProjectiveScale Q e a x y) (sz : ProjectiveScale Q e b x z)
    (same : SameRow Q y z) : a=b := by
  obtain ⟨rb,_,_,m,de,dx,row⟩ := sz
  have byx : ProjectiveScale Q e b x y := ⟨rb,_,_,m,de,dx,fun t =>
    (row t).trans (same t).symm⟩
  obtain ⟨_,_,xx,_⟩ := pair_value p x x
  obtain ⟨_,am⟩ := p.product sy.1 xx.1
  obtain ⟨_,bm⟩ := p.product rb xx.1
  obtain rfl := pair_unique p (scale_pairing_left p sy xx am) (scale_pairing_left p byx xx bm)
  exact p.cancel_right ((diagonal_live p xx).mp nx) am bm

/-- A finite central orbit sample has a finite set of multipliers.
    The construction removes repetitions by decidability on the axis. -/
theorem ordered_sites (p : Spine Q e f o) (nx : ¬ Origin Q x)
    {S : X → Prop} (batch : Batch S)
    (axis : ∀ y, S y → ∃ a, UnitFactor Q e f a ∧ ProjectiveScale Q e a x y) :
    ∃ U, FiniteSites U ∧ (∀ c, U c → UnitFactor Q e f c) ∧
      ∀ c, U c ↔ ∃ y, S y ∧ ProjectiveScale Q e c x y := by
  let P := fun T : X → Prop => ∃ U, FiniteSites U ∧ (∀ c, U c → UnitFactor Q e f c) ∧
      ∀ c, U c ↔ ∃ y, T y ∧ ProjectiveScale Q e c x y
  obtain ⟨T,finite,eq⟩ := batch
  have image : (∀ y, T y → S y) → P T := by
    refine finite (fun A => (∀ y, A y → S y) → P A) ?_ ?_
    · intro _
      exact ⟨_,FiniteSites.empty,fun _ h => h.elim,fun _ =>
        ⟨fun h => h.elim,fun ⟨_,h,_⟩ => h.elim⟩⟩
    intro A y ih sub
    obtain ⟨U,fu,unit,read⟩ := ih (fun z hz => sub z (.inl hz))
    obtain ⟨b,hb,byx⟩ := axis y (sub y (.inr rfl))
    have extend : ∃ V, FiniteSites V ∧ ∀ c, V c ↔ U c ∨ c=b := by
      rcases fu.find (fun a => a=b) (fun a ha => scalar_dec p (unit a ha).radial hb.radial)
        with ⟨a,ha,rfl⟩|none
      · exact ⟨U,fu,fun c => ⟨Or.inl,fun h => h.elim id (fun z => z.symm ▸ ha)⟩⟩
      exact ⟨_,fu.insert (x:=b) (fun h => none b h rfl),fun _ => Iff.rfl⟩
    obtain ⟨V,fv,m⟩ := extend
    refine ⟨V,fv,fun c hc => ((m c).mp hc).elim (unit c) (fun z => z.symm ▸ hb),?_⟩
    intro c
    refine (m c).trans ?_
    constructor
    · rintro (old|rfl)
      · obtain ⟨z,hz,gz⟩ := (read c).mp old
        exact ⟨z,.inl hz,gz⟩
      exact ⟨y,.inr rfl,byx⟩
    rintro ⟨z,hz|rfl,gz⟩
    · exact .inl ((read c).mpr ⟨z,hz,gz⟩)
    exact .inr (ordered_scale_unique p nx gz byx (fun _ => Iff.rfl))
  obtain ⟨U,f,h,g⟩ := image (fun y => (eq y).mpr)
  exact ⟨U,f,h,fun c => (g c).trans (exists_congr fun y => and_congr (eq y).symm Iff.rfl)⟩

#print axioms ordered_scale_unique
#print axioms ordered_sites
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
