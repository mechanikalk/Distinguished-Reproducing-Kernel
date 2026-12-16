import NativeCubicCertificate
import NativeRealGrid
import NativeFourFamilySearch

/-! A separate numerical checker for finite sampling contradictions. A
problem specifies a power, a closed interval of real probe indices and
three radii for the cubic tests. A witness chooses a subinterval for
interpolation and gives four integer weights for moment cancellation. -/
set_option genInjectivity false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
namespace Concise.NativeProbeChecker
open NativeCubicCertificate (Radii Weights Listed)
open NativeUniquePairCodecs.Tokens (Codec pair index tag encode decode decode_encode)
open NativeCompletedScalarAlgebra
open NativeSampling (Sampling)
open NativeCarriedConvolution
universe u

abbrev Problem := Nat × Nat × Nat × Radii
abbrev Evidence := Nat × Weights

def triple : Codec Radii := pair index (pair index index)
def problemWire : Codec Problem := tag 10 (by decide) (pair index (pair index (pair index triple)))
def evidenceWire : Codec Evidence := tag 11 (by decide) (pair index (pair index triple))

def check (p : Problem) (q : Evidence) : Bool :=
  decide (2≤p.1 ∧ p.2.1≤q.1 ∧ q.1+p.1≤p.2.2.1) &&
    NativeCubicCertificate.check p.2.2.2 q.2

def raw (p q : Nat) : Bool :=
  match decode problemWire p,decode evidenceWire q with
  | some a,some b => check a b
  | _,_ => false

theorem raw_iff (p q : Nat) : raw p q=true ↔ ∃ a b,
    decode problemWire p=some a ∧ decode evidenceWire q=some b ∧ check a b=true := by
  unfold raw
  cases decode problemWire p <;> cases decode evidenceWire q <;> simp

theorem raw_encode (p : Problem) (q : Evidence) :
    raw (encode problemWire p) (encode evidenceWire q)=check p q := by
  unfold raw
  rw [decode_encode,decode_encode]

def problem (n : Nat) : Problem := (n+2,0,n+2,NativeCubicCertificate.standard)
def evidence : Evidence := (0,NativeCubicCertificate.primitive)
def problemCode (n : Nat) := encode problemWire (problem n)
def evidenceCode := encode evidenceWire evidence

theorem accepted (n : Nat) : raw (problemCode n) evidenceCode=true := by
  rw [problemCode,evidenceCode,raw_encode,check,Bool.and_eq_true]
  exact ⟨decide_eq_true (by simp [problem,evidence]),NativeCubicCertificate.accepts⟩

theorem short_rejected (n : Nat) :
    raw (encode problemWire (n+2,0,n+1,NativeCubicCertificate.standard)) evidenceCode=false := by
  rw [evidenceCode,raw_encode,check]
  simp [evidence]

theorem error_rejected (n : Nat) :
    raw (problemCode n) (encode evidenceWire (0,270,28,2,180))=false := by
  rw [problemCode,raw_encode,check]
  simp only [problem,NativeCubicCertificate.rejects_changed,Bool.and_false]

noncomputable section
variable {Ω : Type u}

/-- The finite observations that a sampler would have to satisfy. -/
def RealTests (p : Problem) (S : Sampling Ω) (a b : Ω → Scalar) : Prop :=
  ∀ i j : Nat, p.2.1≤i → i≤j → j≤p.2.2.1 →
    NativeRealGrid.Entry S p.1 a b i j

def CubicTests (r : Radii) (S : Sampling Ω) (A B C : Ω → Scalar) : Prop :=
  S.eval (fun x => NativeCubicObstruction.marker (A x) (B x) (C x) 1) 1 ∧
  S.eval (fun x => NativeCubicObstruction.marker (A x) (B x) (C x) (-1)) 1 ∧
  ∀ t, Listed r t → S.eval (fun x => NativeCubicObstruction.diagonal (A x) (B x) (C x) t)
    (NativeCubicObstruction.target t)

structure Meaning (p : Problem) : Prop where
  powers : ∀ (Ω : Type u) (S : Sampling Ω) (a b : Ω → Scalar), ¬ RealTests p S a b
  cubics : ∀ (Ω : Type u) (S : Sampling Ω) (A B C : Ω → Scalar),
    (∀ x, NativeSampling.Nonneg (A x)) → (∀ x, NativeSampling.Nonneg (B x)) →
    ¬ CubicTests p.2.2.2 S A B C

theorem sound (p : Problem) (q : Evidence) (h : check p q=true) : Meaning.{u} p := by
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hp,hl,hr⟩ := of_decide_eq_true h₁
  constructor
  · intro α S a b ht
    apply NativeRealGrid.no_grid S p.1 a b hp q.1 q.1
    apply (NativeRealGrid.triangle_iff _ _ _ _ _).mp
    intro i j hij
    exact ht (q.1+i.val) (q.1+j.val) (by omega) (by omega) (by omega)
  · intro α S A B C ha hb ht
    exact NativeCubicCertificate.checked_obstruction _ _ h₂ S A B C ha hb ht.1 ht.2.1 ht.2.2

theorem raw_sound (p q : Nat) (h : raw p q=true) :
    ∃ a, decode problemWire p=some a ∧ Meaning.{u} a := by
  obtain ⟨a,b,ha,_,hc⟩ := (raw_iff p q).mp h
  exact ⟨a,ha,sound _ _ hc⟩

theorem sound_at (p : Problem) (q : Nat)
    (h : raw (encode problemWire p) q=true) : Meaning.{u} p := by
  obtain ⟨a,ha,hv⟩ := raw_sound.{u} _ _ h
  rw [decode_encode] at ha
  exact (Option.some.inj ha).symm ▸ hv

theorem real_failure {p : Problem} (h : Meaning.{u} p) (n : Nat)
    (S : Sampling Ω) (lab : Ω → RealPoint (n+2)) : ¬ Admits (realRule n p.1 S lab) := by
  intro ha
  have ht := NativeRealKernel.power_tests S _ _ ((real_iff _ _ _ _).mp ha)
  exact h.powers Ω S (fun x => (lab x).val 0) (fun x => (lab x).val 1)
    (fun i j _ _ _ => ht i j (NativeCauchyScalars.star_nat _) (NativeCauchyScalars.star_nat _))

theorem hamilton_failure {p : Problem} (h : Meaning.{u} p) (n : Nat)
    (S : Sampling Ω) (lab : Ω → HamiltonPoint (n+2)) :
    ¬ Admits (quaternionRule n S lab) := by
  intro ha
  have hk := ((quaternion_iff n S lab).mp ha).toReal
  have ht := NativeQuaternion.cubic_tests hk
  exact h.cubics Ω S (fun x => NativeQuaternion.A (lab x).val)
    (fun x => NativeQuaternion.B (lab x).val) (fun x => NativeQuaternion.C (lab x).val)
    (fun x => NativeQuaternion.A_nonneg (lab x).property)
    (fun x => NativeQuaternion.B_nonneg (lab x).property)
    ⟨(ht 1 star_one).1,(ht (-1) (by rw [star_neg,star_one])).1,
      fun t h' => (ht t (NativeCubicCertificate.listed_real h')).2⟩

theorem fano_failure {p : Problem} (h : Meaning.{u} p)
    (S : Sampling Ω) (lab : Ω → FanoPoint) : ¬ Admits (octonionRule S lab) := by
  intro ha
  have hk := NativeOctonion.real_of_full _ _ ((octonion_iff S lab).mp ha)
  have ht := NativeOctonion.cubic_tests _ _ hk
  exact h.cubics Ω S (fun _ => 1) (fun x => NativeOctonion.normSq (lab x).val)
    (fun x => (lab x).val.1) (fun _ => NativeSampling.nonneg_one)
    (fun x => NativeOctonion.normSq_nonneg _ (lab x).property)
    ⟨(ht 1 star_one).1,(ht (-1) (by rw [star_neg,star_one])).1,
      fun t h' => (ht t (NativeCubicCertificate.listed_real h')).2⟩

end
end Concise.NativeProbeChecker
