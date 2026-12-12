import NativeReturnSolution

/-! A single zero of the returned compact kernel on the line through
G²u with direction Gu. The self-adjoint and skew parts of its overlap
carry the two separate constraints. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIncidence
open NativeSelection NativeCompletedScalarAlgebra NativeReturnObservations
open NativeJointDimension (Distinguishes center)
variable {m : Nat}

def line (u v : Vec m) (t : Scalar) : Vec m :=
  fun i => generator u v (generator u v u) i+t*generator u v u i

def Incident (u v : Vec m) (k : ChartKernel true m) (t : Scalar) : Prop :=
  k (probe (line u v t)) (probe u)=0

theorem line_overlap (u v : Vec m) (t : Scalar) :
    overlap (line u v t) u =
      -overlap (generator u v u) (generator u v u)+t*overlap (generator u v u) u := by
  have h (x y : Vec m) : overlap (fun i => x i+t*y i) u = overlap x u+t*overlap y u := by
    unfold overlap
    rw [← sum_mul,← sum_add]
    apply congrArg (sum m)
    funext i
    grind only
  unfold line
  rw [h,generator_skew]

theorem incident_eq (u v : Vec m) (t : Scalar) :
    Incident u v (canonical true m) t ↔
      1+(-overlap (generator u v u) (generator u v u)+t*overlap (generator u v u) u)=0 := by
  change (1+overlap (line u v t) u)^(m+1)=0 ↔ _
  rw [power_zero,line_overlap]

theorem whole_line (u v : Vec m) (h : Readings u v) (t : Scalar) :
    Incident u v (canonical true m) t := by
  obtain ⟨ht,hn⟩ := (readings_iff _ _).mp h
  rw [incident_eq,hn,anchor_response,balanced _ _ ht]
  grind only

theorem single_probe (u v : Vec m) (t : Scalar) (ht : star t=t) (hne : t≠0) :
    Incident u v (canonical true m) t ↔ Readings u v := by
  refine ⟨?_,fun h => whole_line _ _ h t⟩
  rw [incident_eq]
  intro h
  have hs : star (overlap (generator u v u) u)= -overlap (generator u v u) u := by
    rw [overlap_star,generator_skew]
    grind only
  have hc := congrArg star h
  rw [star_add,star_one,star_add,star_neg,overlap_star (generator u v u),
    star_mul,ht,hs,star_zero] at hc
  have ht' : (2 : Scalar)≠0 := NativeCauchyScalars.cast_nat_ne_zero (n:=2) (by decide)
  have hz : 2*(t*overlap (generator u v u) u)=0 := by grind only
  have ha := ((mul_eq_zero_iff _ _).mp hz).resolve_left ht'
  have hb := ((mul_eq_zero_iff _ _).mp ha).resolve_left hne
  unfold Readings
  rw [response_norm]
  change (1+overlap (generator u v u) u)^(m+1)=1 ∧ _
  rw [hb,show (1 : Scalar)+0=1 by grind only,Lean.Grind.Semiring.one_pow]
  exact ⟨rfl,by grind only⟩

/-- Match the first pullback everywhere. Then a single incidence at
slope one suffices, with no quantification over the rest of the line. -/
def Test (u v : Vec m) (k : ChartKernel true m) : Prop :=
  pull u v k=canonical true m ∧ Incident u v (pull u v k) 1

def Fixed (u v : Vec m) (k : ChartKernel true m) : Prop :=
  Test u v k ∧ pull u v (pull u v k)=pull u v k

theorem test_iff (u v : Vec m) (k : ChartKernel true m) : Test u v k ↔ First u v k := by
  have hi := single_probe u v 1 star_one (Ne.symm zero_ne_one)
  constructor
  · rintro ⟨hk,h⟩
    refine ⟨hk,?_⟩
    rw [hk] at h ⊢
    exact hi.mp h
  · rintro ⟨hk,h⟩
    refine ⟨hk,?_⟩
    rw [hk] at h ⊢
    exact hi.mpr h

theorem fixed_iff (u v : Vec m) (k : ChartKernel true m) : Fixed u v k ↔ Loop u v k := by
  unfold Fixed
  rw [test_iff]
  exact ⟨fun ⟨⟨hk,ht⟩,hr⟩ => ⟨hk,hr,ht⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩

theorem consequences {u v : Vec m} {k : ChartKernel true m} (h : Test u v k) :
    m=2 ∧ (∀ t, Incident u v (pull u v k) t) ∧
      Distinguishes (fun x => pull u v k x (probe u)=0) := by
  have hf := (test_iff _ _ _).mp h
  have he := hf.2
  rw [h.1] at he
  refine ⟨first_dimension hf,?_,probe (line u v 1),center true m,h.2,?_⟩
  · rw [h.1]
    exact whole_line u v he
  · rw [h.1]
    exact fun hz => zero_ne_one (hz.symm.trans (kernel_zero true u))

theorem fixed_characterization (u v : Vec m) (k : ChartKernel true m) :
    Fixed u v k ↔ Joint u v ∧ k=canonical true m :=
  (fixed_iff _ _ _).trans (loop_iff _ _ _)

end Concise.NativeIncidence
