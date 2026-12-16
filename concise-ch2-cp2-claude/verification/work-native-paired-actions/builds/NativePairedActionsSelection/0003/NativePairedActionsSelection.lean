import NativePairedActionsUnmeasured
import NativePairedActionsExamples

/-! The whole motion law yields both readings and all operations without any balance test. Exact return of the labels costs just the test at a single cell. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def AtUnit (K : X → X → X → Prop) (e f o : X) :=
  ∀ z, K e e z → MeasureAt K e f o e z

theorem motion_reconstitute (h : MotionData K e f o) (v : Projected K e f o A) :
    Agree (Reconstitute A) (Dual (KernelEdges K) e true) := by
  obtain ⟨g,t⟩ := h.identify ((motion_projected h).mp v)
  exact fun x y z => (Flow.identify t (fun u => Scan (Flow.Contact A) u x y z)).trans
    ((scan_under g e x y z).symm.trans (scan_dual h.spine x y z))

theorem motion_arithmetic (h : MotionData K e f o) (v : Projected K e f o A) :
    let J := Reconstitute A
    Rebuilds J e f o ∧ Projected J e f o A ∧ Calculates K e f o A ∧
    (∀ M N, Action K o M N ↔ Action J o M N) ∧
    (∀ x y q t, Flow.Rebuild A x y q t ↔ Ratios K e f o x y q t) ∧
    (Agree K J ↔ Rebuilds K e f o) := by
  have r := motion_reconstitute h v
  obtain ⟨m,g,_⟩ := h.projection r
  have l := rebuilds_iff.mpr (pencil_data_iff.mp m)
  have a := motion_frame h
  have j := (a.same_projections l.1 g).mp v
  exact ⟨l,j,a.same_calculations l.1 g (l.input.calculates l.occupied j),
    motion_projection_actions h r,fun x y q t =>
      (l.input.both_readings l.occupied j x y q t).trans (a.same_ratios l.1 g x y q t).symm,
    (h.fixed r).symm.trans (pencil_data_iff.trans rebuilds_iff.symm)⟩

theorem unit_iff : Rebuilds K e f o ↔ MotionData K e f o ∧ AtUnit K e f o := by
  have pivot (h : MotionData K e f o) (z : X) :
      MeasureAt K e f o e z ↔ Dual (KernelEdges K) e true e e z :=
    (motion_frame h).measure.trans
      ((scan_iff h.spine (h.spine.unit_pair (.inl rfl))).symm.trans (scan_dual h.spine e e z))
  constructor
  · intro d
    have p := pencil_data_iff.mpr (rebuilds_iff.mp d)
    exact ⟨p.motion,fun z k => (pivot p.motion z).mpr ((p.agree e e z).mp k)⟩
  · rintro ⟨h,t⟩
    apply rebuilds_iff.mpr
    apply pencil_data_iff.mp
    apply (h.diagonal (L:=Dual (KernelEdges K) e true) (fun _ _ _ => Iff.rfl)).mpr
    obtain ⟨u,_,k⟩ := h.total e e
    obtain ⟨_,_,_,one⟩ := dual_value h.spine h.anchor h.comm true e e
    exact fun z => ⟨fun j => (pivot h z).mp (t _ j),fun b =>
      ((one _ ((pivot h u).mp (t _ k))).trans (one _ b).symm) ▸ k⟩

theorem Rebuilds.depth (h : Rebuilds K e f o) (k : K e e t) :
    let Q := KernelEdges K
    Path Q e U V z t ↔ ∃ i j,
      (Advance Q e U V e i ∨ Advance Q e V U e i) ∧
      (Advance Q e U V i j ∨ Advance Q e V U i j) ∧
      (Advance Q e U V j z ∨ Advance Q e V U j z) :=
  (free_iff.mpr (pencil_data_iff.mpr (rebuilds_iff.mp h))).depth k

theorem first_unit (d : Datum K e f o) :
    let J := Projective.form (KernelEdges K) e true
    MotionData J e f o ∧ ¬ AtUnit J e f o ∧
    ∀ A, Projected J e f o A → Calculates J e f o A ∧
      Agree K (Reconstitute A) ∧ ¬ Agree J (Reconstitute A) := by
  have p := pencil_data_iff.mpr d
  have m := motion_iff.mpr (first_uncalibrated p.spine p.anchor p.comm).1
  have a := first_example d
  have b := a.2.2.1
  have l := rebuilds_iff.mpr d
  refine ⟨m,fun t => a.2.2.2.2.2.2.2 (unit_iff.mpr ⟨m,t⟩).input,?_⟩
  intro A v
  have u := (l.1.same_projections b a.1.incidence).mpr v
  have j := motion_arithmetic m v
  have r : Agree K (Reconstitute A) := fun x y z =>
    (l.2 x y z).trans (l.input.reconstitute l.occupied u x y z).symm
  exact ⟨j.2.2.1,r,fun h => first_distinct p (fun x y z => (r x y z).trans (h x y z).symm)⟩

#print axioms AtUnit
#print axioms motion_reconstitute
#print axioms motion_arithmetic
#print axioms unit_iff
#print axioms Rebuilds.depth
#print axioms first_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
