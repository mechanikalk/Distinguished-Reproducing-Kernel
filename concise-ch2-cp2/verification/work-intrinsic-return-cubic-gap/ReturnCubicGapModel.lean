import ReturnCubicGapRational
import ReturnCubicGapTower
import ReturnCubicGapComplex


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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

open Concise.FieldModel Concise.ClaudeModel

/-- The compact table omits an existing label. The label is specified
    by the addition on the incidence recovered from this very table. -/
theorem cb_omission {G : Type} [Fld G] (gap : ∀ t : G, t*t*t ≠ Fld.one + Fld.one) :
    let K := Entries (compactPoint (F:=G))
    ∃ d, Plus (Links K) pe pf pe pe d ∧ ∀ x y, ¬ K x y d := by
  intro K
  have eq := (ReflectionExamples.model_frame G).2
  refine ⟨_,Mesh.ray_plus eq Fld.one Fld.one,?_⟩
  intro x y t
  have w := congrArg (fun z : Pt G => z.1) t
  exact gap (Fld.one + ClaudeModel.h x y) w

/-- All tests below hold on the same instance, with the same unit.
    Every scalar has a square root and the history starting at the
    unit reaches every finite batch. -/
theorem cb_model :
    ∃ (X : Type) (K L : X → X → X → Prop) (e f o d : X) (A : Nat → X → Prop),
      ReturnsAt K e f o ∧ rf_law (Links K) e o ∧ Start (Links K) e f o ∧
      rf_solution (Links K) e K L ∧ rf_observe (Links K) e K L ∧
      Plus (Links K) e f e e d ∧ (∀ x y, ¬ K x y d) ∧
      (∀ a, Radial (Links K) e a → ∃ b, Times (Links K) e f b b a) ∧
      (∀ u, dg_uniform K u ↔ u=e) ∧ (∀ x, ∃ w, Temperature.Response K e f x 3 2 w) ∧
      (∀ i j, Temperature.Decays K e f i j ↔ j < i) ∧ Expands K K ∧
      (∀ x, A 0 x ↔ x=e) ∧
      (∀ S : X → Prop, Batch S → ∃ m, ∀ n, m ≤ n → ∀ x, S x → A n x) ∧
      ∀ n, Batch (A n) ∧ cl_larger K (A n) (A (n+1)) ∧ nx_stage K L (A n) (A (n+1)) ∧
        ro_keep (Links K) (A n) (A (n+1)) := by
  obtain ⟨r,heat,asym⟩ := PolarLift.polar_model_total
  have joint := (positive_selection r).mpr ((ordered_thermal_iff r).mp ⟨fun x _ => heat x,asym⟩)
  have full := (cl_iff r).mpr ((script_sign_history_iff r).mpr joint)
  have law := rf_law_iff.mpr ((ev_rebuilt r).2.2.mpr full)
  obtain ⟨p,anc,ab,k⟩ := geometry r
  have st := start_iff.mpr ((commute_presents p).mpr ⟨anc,(commute_abelian p).mpr ab⟩)
  have squares := (ev_square_iff p ab).mp (rf_forward law).2
  have j := tn_direct law
  have adm := rf_exist.mpr ⟨_,_,_,j⟩
  obtain ⟨axis,unit,_⟩ := (rf_selection adm).mp j
  let l := Euclid.complexListing
  let pts := Listing.prod l l
  obtain ⟨A,start,cover,grow⟩ := ro_run (nx_partner r) pts.encode pts.back (ro_invariant r full)
  obtain ⟨d,add,miss⟩ := cb_omission (cb_complex (cb_series cb_rational))
  exact ⟨_,_,_,_,_,_,d,A,r,law,st,
    (rf_selection adm).mpr ⟨axis,unit,k,fun _ _ _ => Iff.rfl⟩,
    (rf_seen (rf_forward law).1).mpr ⟨k,fun _ _ _ => Iff.rfl⟩,
    add,miss,squares,dg_uniform_iff r,heat,fun _ _ => Temperature.sharp r,
    (Release.reflects (datum_full r.datum)).1,start,cover,grow⟩

#print axioms cb_omission
#print axioms cb_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
