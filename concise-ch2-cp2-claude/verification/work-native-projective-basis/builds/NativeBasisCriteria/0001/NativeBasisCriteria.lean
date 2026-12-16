import NativeBasisFresh
import NativeBasisTransfer

/-! A projective form of the three initial row conditions. These tests
refer only to incidences, point marks, states and their emissions.
No number system is supplied to the tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}


def Orbit (Q : X → X → Prop) (e i : X) :=
  ∃ S, Bridge Q Q S ∧ S e i

def Visits (Q : X → X → Prop) (e i x : X) := ∃ U, Run Q e i U x

def Coverage (Q : X → X → Prop) (e i : X) :=
  ∀ x y, Radial Q e x → Radial Q e y → Q x y → Visits Q e i x ∨ Visits Q e i y

structure Intrinsic (Q : X → X → Prop) (e f i : X) : Prop where
  geometry : Geometric Q e f i
  orbit : Orbit Q e i
  cover : Coverage Q e i
  limits : SelectedLimits Q e f i

structure Full (Q : X → X → Prop) (e f i : X) : Prop where
  geometry : Geometric Q e f i
  orbit : Orbit Q e i
  cover : Coverage Q e i
  limits : Flow.TableLimits Q e f i

def Emits (Q : X → X → Prop) (e i : X) :=
  ∀ {U}, Flow.Printed Q e i U → Flow.FastGraph Q e U → Live Q e U

theorem Full.intrinsic (c : Full Q e f i) : Intrinsic Q e f i :=
  ⟨c.geometry,c.orbit,c.cover,select_limits c.limits⟩

theorem Intrinsic.full (c : Intrinsic Q e f i) (emit : Emits Q e i) : Full Q e f i :=
  ⟨c.geometry,c.orbit,c.cover,c.limits.all_limits emit⟩

theorem Intrinsic.turning (c : Intrinsic Q e f i) : Turning Q e f i :=
  let p := geometric_iff.mp c.geometry
  ⟨p,turn_of_motion p c.orbit⟩

theorem Intrinsic.basic (c : Intrinsic Q e f i) : Basic Q e f i :=
  c.turning.basic c.limits

theorem visits_iff (h : Basic Q e f i) (x : X) :
    Visits Q e i x ↔ PointReached Q e f i x := by
  constructor
  · rintro ⟨_,u⟩
    obtain ⟨_,v,_⟩ := run_to_rapid h u
    exact ⟨_,v⟩
  · rintro ⟨_,v⟩
    obtain ⟨_,u,_⟩ := rapid_to_run h v
    exact ⟨_,u⟩

theorem point_finish (h : Basic Q e f i) (l : SelectedLimits Q e f i)
    {V : Nat → X} (v : PointRapid Q e f i V) : ∃ x, PointTends Q e f i V x := by
  obtain ⟨C,view,rapid⟩ := v
  obtain ⟨_,pr,ind⟩ := trace_of_stream h C
  obtain ⟨x,g⟩ := l.finish pr ((fast_iff h ind).mpr rapid) (printed_live h ind view)
  exact ⟨x,(end_iff h ind view x).mp g⟩

theorem Intrinsic.point_limits (c : Intrinsic Q e f i) : Limits Q e f i :=
  ⟨point_finish c.basic c.limits,fun x y rx ry edge =>
    (c.cover x y rx ry edge).imp (visits_iff c.basic x).mp (visits_iff c.basic y).mp,
    keep_slices c.basic c.limits⟩

theorem Intrinsic.inputs (c : Intrinsic Q e f i) : Three Q e f i :=
  geometric_limits.mp ⟨c.geometry,c.point_limits⟩

theorem intrinsic_iff : Intrinsic Q e f i ↔ Three Q e f i := by
  refine ⟨Intrinsic.inputs,fun h => ⟨geometric_iff.mpr (panel_of_three h),motion_of_three h,
    ?_,selected_of_three h⟩⟩
  intro x y rx ry hit
  have g := basic_of_three h
  exact ((limits h).cover x y rx ry hit).imp (visits_iff g x).mpr (visits_iff g y).mpr

theorem rows_iff : Intrinsic Q e f i ↔ InitialRows Q e f i :=
  intrinsic_iff.trans initial_rows.symm

theorem full_iff : Full Q e f i ↔ Flow.Ready Q e f i := by
  refine ⟨fun c => ⟨rows_iff.mp c.intrinsic,c.limits⟩,?_⟩
  rintro ⟨r,l⟩
  obtain ⟨g,a,k,_⟩ := rows_iff.mpr r
  exact ⟨g,a,k,l⟩

#print axioms Intrinsic.basic
#print axioms Intrinsic.point_limits
#print axioms rows_iff
#print axioms full_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
