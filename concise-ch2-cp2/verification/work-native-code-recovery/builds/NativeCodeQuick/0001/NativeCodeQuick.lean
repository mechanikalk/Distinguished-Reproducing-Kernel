import NativeCodeSamples
import NativeCodeStreams

/-! A stream of presentations is quick when the same point values
have a fast presentation. The test allows unreduced codes. It can be
transported without an infinite comparison of the two diagrams. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i : X} {a b c : Y} {C D : Nat → GaussianCode} {U : Nat → X}

def Quick (Q : X → X → Prop) (e f : X) (C : Nat → GaussianCode) :=
  ∃ D, Fast Q e f D ∧ ∀ n, Form.Equal (.ofCode (C n)) (.ofCode (D n)) Q e f

theorem quick_iff (h : Three Q e f i) (k : Three R a b c) :
    Quick Q e f C ↔ Quick R a b C := by
  constructor
  · rintro ⟨D,fast,same⟩
    exact ⟨D,(fast_iff h k).mp fast,fun n => (Form.transfer h k _ _).mp (same n)⟩
  · rintro ⟨D,fast,same⟩
    exact ⟨D,(fast_iff h k).mpr fast,fun n => (Form.transfer h k _ _).mpr (same n)⟩

theorem quick_iff_rapid (h : Three Q e f i) (g : Realizes Q e f i C U) :
    Quick Q e f C ↔ PointRapid Q e f i U := by
  constructor
  · rintro ⟨D,fast,same⟩
    refine ⟨D,?_,fast⟩
    intro n
    obtain ⟨_,enc⟩ := encode h (D n)
    have eq := (Form.test h ((Form.at_code h).mpr (g n)) ((Form.at_code h).mpr enc)).mpr (same n)
    exact eq.symm ▸ enc
  · rintro ⟨D,enc,fast⟩
    exact ⟨D,fast,fun n =>
      (Form.test h ((Form.at_code h).mpr (g n)) ((Form.at_code h).mpr (enc n))).mp rfl⟩

theorem quick_congr (eq : ∀ n, C n = D n) : Quick Q e f C ↔ Quick Q e f D := by
  constructor
  · rintro ⟨E,fast,same⟩
    exact ⟨E,fast,fun n => eq n ▸ same n⟩
  · rintro ⟨E,fast,same⟩
    exact ⟨E,fast,fun n => (eq n).symm ▸ same n⟩

def QuickSamples (Q : X → X → Prop) (e f : X) (S : Nat → SampleValues GaussianCode) :=
  Quick Q e f (fun n => (S n).product) ∧
  Quick Q e f (fun n => (S n).firstStar) ∧
  Quick Q e f (fun n => (S n).productStar) ∧
  Quick Q e f (fun n => (S n).firstNorm) ∧
  Quick Q e f (fun n => (S n).productNorm) ∧
  Quick Q e f (fun n => (S n).increment) ∧
  Quick Q e f (fun n => (S n).denominator) ∧
  Quick Q e f (fun n => (S n).reciprocal)

theorem quick_samples_iff (h : Three Q e f i) (k : Three R a b c)
    (C D : Nat → GaussianCode) :
    QuickSamples Q e f (fun n => sample_codes h (C n) (D n)) ↔
    QuickSamples R a b (fun n => sample_codes k (C n) (D n)) := by
  have field (p : SampleValues GaussianCode → GaussianCode) :
      Quick Q e f (fun n => p (sample_codes h (C n) (D n))) ↔
      Quick R a b (fun n => p (sample_codes k (C n) (D n))) :=
    (quick_iff h k).trans (quick_congr (fun n => congrArg p (sample_codes_agree h k (C n) (D n))))
  exact and_congr (field SampleValues.product) (and_congr (field SampleValues.firstStar)
    (and_congr (field SampleValues.productStar) (and_congr (field SampleValues.firstNorm)
    (and_congr (field SampleValues.productNorm) (and_congr (field SampleValues.increment)
    (and_congr (field SampleValues.denominator) (field SampleValues.reciprocal)))))))

theorem quick_samples_rapid (h : Three Q e f i) {S : Nat → SampleValues GaussianCode}
    {s : Nat → SampleValues X} (g : ∀ n, SampleValues.Encoded Q e f i (S n) (s n)) :
    QuickSamples Q e f S ↔
      PointRapid Q e f i (fun n => (s n).product) ∧
      PointRapid Q e f i (fun n => (s n).firstStar) ∧
      PointRapid Q e f i (fun n => (s n).productStar) ∧
      PointRapid Q e f i (fun n => (s n).firstNorm) ∧
      PointRapid Q e f i (fun n => (s n).productNorm) ∧
      PointRapid Q e f i (fun n => (s n).increment) ∧
      PointRapid Q e f i (fun n => (s n).denominator) ∧
      PointRapid Q e f i (fun n => (s n).reciprocal) := by
  unfold QuickSamples
  repeat' apply and_congr
  · exact quick_iff_rapid h (fun n => (g n).1)
  · exact quick_iff_rapid h (fun n => (g n).2.1)
  · exact quick_iff_rapid h (fun n => (g n).2.2.1)
  · exact quick_iff_rapid h (fun n => (g n).2.2.2.1)
  · exact quick_iff_rapid h (fun n => (g n).2.2.2.2.1)
  · exact quick_iff_rapid h (fun n => (g n).2.2.2.2.2.1)
  · exact quick_iff_rapid h (fun n => (g n).2.2.2.2.2.2.1)
  · exact quick_iff_rapid h (fun n => (g n).2.2.2.2.2.2.2)

#print axioms Quick
#print axioms quick_iff
#print axioms quick_iff_rapid
#print axioms quick_congr
#print axioms QuickSamples
#print axioms quick_samples_iff
#print axioms quick_samples_rapid
end Concise.NativeIncidenceDiagram.LocalBook.Profile
