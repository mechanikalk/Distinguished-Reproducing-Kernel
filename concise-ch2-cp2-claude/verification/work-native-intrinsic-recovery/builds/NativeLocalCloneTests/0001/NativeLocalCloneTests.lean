import NativeLocalCloneReflection

/-! Drawing comparisons survive duplicating the corner. Unit motion
gives the signed arithmetic rules. Projecting a numeral to the old
chart excludes a positive cycle, which gives code agreement without
using a separation assumption. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
noncomputable section
namespace Concise.NativeIncidenceDiagram.Clone
open NativeIncidencePlane (Origin Radial Same Corner Grid Plus Times Opposite Conjugate AddPoint ChartMap)
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag)
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)
local notation "π" => collapse C
local notation "R" => relation C
local notation "E" => some C.E
local notation "F" => some C.F
local notation "I" => some (C.axisPoint imag)
variable {a b c d x y z : Option X}

open NativeIncidencePlane (Numeral Inverse Difference)
open GaussianTerm (Draw)

theorem numeral (n : Nat) (h : Numeral R E F n x) : Numeral Q C.E C.F n (π x) := by
  induction n generalizing x with
  | zero => exact (origin C).mp h
  | succ n ih =>
    obtain ⟨w,hw,hx⟩ := h
    exact ⟨π w,ih hw,(plus C).mp hx⟩

theorem codes : CodeAgreement R E F := by
  have p := moves C
  have u := p.units (reflection C) (p.full_rays (reflection C) (projection C))
  have apart (n : Nat) (x) (hn : Numeral R E F n.succ x) (ho : Origin R x) : False :=
    (chart_steps C).apart n _ (numeral C _ hn) ((origin C).mp ho)
  have s : IntegerSteps R E F :=
    ⟨u.draw,apart,u.plus_zero,u.plus_step,u.times_zero,u.times_step⟩
  exact s.code_arithmetic

private theorem witness {A : Option X → Prop} {B : X → Prop}
    (h : ∀ x, A x ↔ B (π x)) : (∃ x, A x) ↔ ∃ x, B x :=
  ⟨fun ⟨x,hx⟩ => ⟨π x,(h x).mp hx⟩,fun ⟨x,hx⟩ => ⟨some x,(h _).mpr hx⟩⟩

theorem draw (t : GaussianTerm) :
    Draw R E F I t x ↔ Draw Q C.E C.F (C.axisPoint imag) t (π x) := by
  induction t generalizing x with
  | zero => exact origin C
  | one =>
    exact ⟨fun eq => congrArg π eq,fun eq => (axis_inj C (.inl rfl) (x:=E) (y:=x) (Eq.symm eq)).symm⟩
  | imag =>
    exact ⟨fun eq => congrArg π eq,fun eq =>
      (axis_inj C (C.on_axis _) (x:=I) (y:=x) (Eq.symm eq)).symm⟩
  | neg t ih =>
    rw [Draw,Draw]
    exact witness C (fun _ => and_congr ih (opposite C))
  | add t u ih jh =>
    rw [Draw,Draw]
    exact witness C (fun _ => and_congr ih (witness C (fun _ => and_congr jh (plus C))))
  | mul t u ih jh =>
    rw [Draw,Draw]
    exact witness C (fun _ => and_congr ih (witness C (fun _ => and_congr jh (times C))))
  | inv t ih =>
    rw [Draw,Draw]
    exact witness C (fun _ => and_congr ih (times C (c:=E)))

theorem encoded (q : GaussianCode) :
    Encoded R E F I q x ↔ Encoded Q C.E C.F (C.axisPoint imag) q (π x) :=
  exists_congr (fun t => and_congr Iff.rfl (draw C t))

theorem norm : NormGraph R E F x y ↔ NormGraph Q C.E C.F (π x) (π y) :=
  witness C (fun _ => and_congr (conjugate C) (times C))

theorem within (q : GaussianCode) :
    Within R E F I x y q ↔ Within Q C.E C.F (C.axisPoint imag) (π x) (π y) q := by
  unfold Within
  exact witness C fun _ => witness C fun _ => witness C fun _ => witness C fun _ =>
    witness C fun _ => and_congr (plus C) (and_congr (norm C)
      (and_congr (norm C) (and_congr (plus C) (encoded C q))))

variable {u : Nat → Option X}

theorem rapid :
    Rapid R E F I u ↔ Rapid Q C.E C.F (C.axisPoint imag) (fun n => π (u n)) :=
  exists_congr (fun _ => and_congr (forall_congr' (fun _ => encoded C _)) Iff.rfl)

theorem tends (h : Rapid R E F I u) :
    Tends R E F I u x ↔ Tends Q C.E C.F (C.axisPoint imag) (fun n => π (u n)) (π x) := by
  obtain ⟨c,hc,_⟩ := h
  have ax (n : Nat) : Radial Q C.E (π (u n)) := by
    obtain ⟨t,_,ht⟩ := hc n
    exact (axis C).mp (PencilMoves.drawn_axis (reflection C) ⟨t,ht⟩)
  constructor
  · intro hu q hq
    obtain ⟨m,hm⟩ := hu q hq
    exact ⟨m,fun n hn => (hm n hn).imp (congrArg π) (within C q).mp⟩
  · intro hu q hq
    obtain ⟨m,hm⟩ := hu q hq
    exact ⟨m,fun n hn => (hm n hn).imp (axis_inj C (ax n)) (within C q).mpr⟩

theorem arrival :
    PointRapidTo R E F I u x ↔
    PointRapidTo Q C.E C.F (C.axisPoint imag) (fun n => π (u n)) (π x) := by
  rw [(codes C).arrival,(chart_ground C).point.codes.arrival]
  exact ⟨fun h => ⟨(rapid C).mp h.1,(tends C h.1).mp h.2⟩,
    fun h => ⟨(rapid C).mpr h.1,(tends C ((rapid C).mpr h.1)).mpr h.2⟩⟩

#print axioms codes
#print axioms draw
#print axioms arrival
end Concise.NativeIncidenceDiagram.Clone
