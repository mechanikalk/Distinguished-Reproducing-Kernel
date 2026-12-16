import BinaryReturnReframe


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

/-- The intermediate result does not require a positive hit.
    Any actual incidence, at either end of any comparison, supplies a return. -/
def br_weak (K : X → X → X → Prop) (e f o : X) :=
  br_base K e f o ∧ AxisCover K e o ∧ Origin (Links K) o ∧ (¬ Origin (Links K) e) ∧
    ∀ x y, Links K x y → ∃ i, Partner K f i ∧ ReturnsAt K e i o

theorem br_begin (g : Agree K (br_table L e f o)) (part : ∀ x, ob_occurs K x)
    (miss : ¬ K e e e) (one : rl_once L e o) (test : rl_patch L e f) :
    br_weak K e f o := by
  obtain ⟨x,y,z,k⟩ := ob_active (part e)
  obtain ⟨_,_,h,t,b,tick,stop,_,path⟩ := (g x y z).mp k
  have live : ¬ Origin L e := by
    intro he
    have all (a : X) : Origin L a := by
      intro u hit
      obtain ⟨w,ew⟩ := br_axis_hit g hit
      exact he w ew
    have row : SameRow L o e :=
      fun j => ⟨fun t => (all o j t).elim,fun t => (he j t).elim⟩
    exact miss (br_transfer g part (br_seen (total_probe_rows links_swap row (fun _ => Iff.rfl))) e
      |>.mp (br_unit g part (all o) e))
  have rad {a} (ra : Radial L e a) : a=o ∨ Partner K e a ∧ ∀ b, SameRow L a b → b=a := by
    rcases rl_one_hit one ra with eq|⟨⟨_,_,m,ea⟩,pin⟩
    · exact .inl eq
    exact .inr ⟨⟨_,_,br_lift g part m,ea⟩,pin⟩
  have ho : Origin L o := by
    obtain ⟨_,F,_,scan,fin,_⟩ := id stop
    have cases := scan (fun G _ _ => G=ProbeSymmetry L ∨ ∃ z, Origin L z)
      (.inl rfl) (by
        rintro _ _ _ _ _ _ _ ⟨_,_,_,_,_,turn,_⟩ _
        obtain ⟨c,zero,_⟩ := turn.2.1
        exact .inr ⟨c,zero⟩)
    rcases cases with eq|⟨c,hc⟩
    · subst F
      have base : br_stop L e f o e :=
        ⟨e,ProbeSymmetry L,o,fun _ init _ => init,fin,fun _ => Iff.rfl⟩
      have ea := br_axes g (part e)
      exact (miss ((g e e e).mpr ⟨ea,ea,h,e,h,tick,base,tick,fun _ init _ => init⟩)).elim
    have co := (rad (zero_axis hc)).resolve_right (fun p => p.1.live live hc)
    exact co ▸ hc
  have ax := rl_axes_from rad ho live
  refine ⟨br_basis g part,ax.1,ho,live,?_⟩
  intro u v hit
  obtain ⟨_,ex⟩ := br_axis_hit g hit
  obtain ⟨i,pi,w,site,p⟩ := br_frame_at g part ho (br_thin stop) ax ex test
  exact ⟨i,pi,br_closed w site p one fun a b c => (g a b c).trans (br_reframe p w pi a b c)⟩

theorem br_not_empty (q : br_weak K e f o) :
    ¬¬ ∃ i, Partner K f i ∧ ReturnsAt K e i o :=
  fun no => q.2.2.2.1 (fun t h => no (q.2.2.2.2 e t h))

theorem br_zero (q : br_weak K e f o) (z : Origin L x) : x=o :=
  (q.2.1 x ⟨_,zero_axis z,fun _ => Iff.rfl⟩).resolve_right (fun px => px.live q.2.2.2.1 z)

theorem br_pin (q : br_weak K e f o)
    (pin : ∀ i, Partner K f i → ReturnsAt K e i o → SameRow L x y) : SameRow L x y := by
  intro z
  constructor
  · intro hit
    obtain ⟨i,fi,r⟩ := q.2.2.2.2 _ _ hit
    exact (pin i fi r z).mp hit
  intro hit
  obtain ⟨i,fi,r⟩ := q.2.2.2.2 _ _ hit
  exact (pin i fi r z).mpr hit

#print axioms br_weak
#print axioms br_begin
#print axioms br_not_empty
#print axioms br_zero
#print axioms br_pin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
