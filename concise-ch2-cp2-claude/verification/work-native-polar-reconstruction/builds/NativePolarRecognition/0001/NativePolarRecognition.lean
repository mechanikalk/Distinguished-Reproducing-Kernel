import NativePolarDecoding
import NativePolarMetric
import NativePolarOperators
import NativePolarRigidity
import NativePolarTransport
import NativePolarLimitControl

/-! The intrinsic conditions characterize a plane. No frame, dimension
or field of scalars is an input to Compatible. In the other direction
the recovered chart realizes all of the incidence and sequence tests. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap)
open NativeCauchyScalars (imag)
open NativeSelection (vec Vec)
open NativeRelationSelection (orthogonal)
open NativeDirectUpdate (Fixed)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def asRelabel (C : ChartMap Q) : Relabel (@orthogonal 2) Q :=
  ⟨C.atPoint,C.inj,fun x => by
    obtain ⟨a,b,h⟩ := C.exists_xy x
    exact ⟨vec a b,h⟩,fun x y => (C.incidence x y).symm⟩

theorem chart_frame (C : ChartMap Q) : Frame Q C.E C.F :=
  ((asRelabel C).frame _ _).mp frame_exists

theorem chart_calibrates (C : ChartMap Q) : Calibrates Q C.E C.F (C.axisPoint imag) :=
  ⟨chart_pencils C,chart_geometric C,limits_iff.mpr (chart_limits C)⟩

theorem Calibrates.chart (h : Calibrates Q e f i) (no : ¬ Box Q) :
    ∃ C : ChartMap Q, C.E=e ∧ C.F=f ∧ C.axisPoint imag=i ∧
      ∀ a x, Named Q e f i a x ↔ x=C.axisPoint a :=
  (limits_iff.mp h.2.2).chart h.2.1.finite h.1 no

theorem Calibrates.frame (h : Calibrates Q e f i) (no : ¬ Box Q) : Frame Q e f := by
  obtain ⟨C,rfl,rfl,_⟩ := h.chart no
  exact chart_frame C

theorem calibrates_iff (l : Relabel (@orthogonal 2) Q) :
    (∃ i, Calibrates Q e f i) ↔ Frame Q e f := by
  constructor
  · rintro ⟨_,h⟩
    exact h.frame (l.plane.mp ((plane_iff _).mpr rfl)).2
  · intro h
    obtain ⟨C,rfl,rfl⟩ := chart_of_frame l h
    exact ⟨_,chart_calibrates C⟩

theorem compatible_iff (Q : X → X → Prop) :
    Compatible Q ↔ Nonempty (Relabel (@orthogonal 2) Q) := by
  constructor
  · rintro ⟨hb,_,_,_,h⟩
    obtain ⟨C,_⟩ := h.chart ((unmarked Q).mp hb).2
    exact ⟨asRelabel C⟩
  · rintro ⟨l⟩
    obtain ⟨e,f,h,_⟩ := l.witness.mp witness_two
    exact ⟨(size_of_shape l).mpr rfl,e,f,(calibrates_iff l).mpr h⟩

theorem compatible_size {m : Nat} (l : Relabel (@orthogonal m) Q) :
    Compatible Q ↔ m=2 := by
  constructor
  · exact fun h => (size_of_shape l).mp h.1
  · rintro rfl
    exact (compatible_iff _).mpr ⟨l⟩

theorem recognizes_iff (k j : X → X → X) :
    Recognizes k j ↔ Realizable (Incidence k) ∧ Consistent k j := by
  constructor
  · rintro ⟨hb,e,f,i,a,g,s,t,h,he,hf,hk,hj⟩
    have r := (compatible_iff _).mp ⟨hb,e,f,i,h⟩
    exact ⟨⟨2,r⟩,hb,e,f,a,g,s,t,h.frame ((unmarked _).mp hb).2,he,hf,hk,hj⟩
  · rintro ⟨⟨m,⟨l⟩⟩,hb,e,f,a,g,s,t,h,he,hf,hk,hj⟩
    obtain rfl := (size_of_shape l).mp hb
    obtain ⟨i,hi⟩ := (calibrates_iff l).mpr h
    exact ⟨hb,e,f,i,a,g,s,t,hi,he,hf,hk,hj⟩

theorem compatible_pair {k j : X → X → X} (h : Recognizes k j) :
    Compatible (Incidence k) := by
  obtain ⟨hb,e,f,i,_,_,_,_,h',_⟩ := h
  exact ⟨hb,e,f,i,h'⟩

/-- A relation can pass every finite Gaussian incidence test and the
three shape readings without being compatible. -/
theorem gaussian_gap :
    ∃ Q : Vec 2 → Vec 2 → Prop, GaussianEdges Q ∧
      (∃ b, Fixed b ∧ ReadsShape Q b) ∧ UniqueHits Q id ∧ TwoHits Q id ∧ ¬ Compatible Q := by
  obtain ⟨Q,_,_,_,_,_,hg,hp,_,_,hu,ht,_,hn⟩ := polar_passage_omission
  exact ⟨Q,hg,(unmarked _).mpr hp,hu,ht,fun h => hn ⟨2,(compatible_iff _).mp h⟩⟩

#print axioms compatible_iff
#print axioms recognizes_iff
#print axioms gaussian_gap
end Concise.NativeIncidenceDiagram
