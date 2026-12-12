import NativeReplayMeaning

/-! Soundness at every possible choice of the relation and the three
marks. There are no premises on the ambient point type. The forward
rules reconstruct a chart. The return rules read tests from it. -/
set_option genInjectivity false
set_option maxHeartbeats 10000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.Journal
open NativeClosureProof
open NativeIncidencePlane (Origin Radial Plus Times Conjugate Numeral Inverse Pairing)
open NativeRelationSelection (orthogonal)
open NativeCauchyScalars (imag)
open NativeIncidenceClaims (fullBits)
variable {X : Type}

theorem sound_rules (Q : X → X → Prop) (e f i : X) : Models (meaning Q e f i) rules := by
  unfold rules
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    change ¬ Box Q
    obtain ⟨l⟩ := h19
    exact (l.plane.mp ((plane_iff _).mpr rfl)).2
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h15 : Pencils Q e f := pre 15 (by decide)
    change LeanPencils Q e f
    exact h15.leanPencils
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h16 : GeometricDrawings Q e f i := pre 16 (by decide)
    change LeanDrawings Q e f i
    exact h16.leanDrawings
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h14 : MarkedChart Q e f i := pre 14 (by decide)
    change RapidTests Q e f i
    obtain ⟨C,rfl,rfl,rfl⟩ := h14
    exact (chart_ground C).rapid
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h14 : MarkedChart Q e f i := pre 14 (by decide)
    change MeetsEdges Q e f i
    obtain ⟨C,rfl,rfl,rfl⟩ := h14
    exact (chart_ground C).hits
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h3 : RapidTests Q e f i := pre 3 (by decide)
    have h2 : LeanDrawings Q e f i := pre 2 (by decide)
    have h1 : LeanPencils Q e f := pre 1 (by decide)
    change Separates Q e f i
    exact h3.separates h2 h1
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h3 : RapidTests Q e f i := pre 3 (by decide)
    have h5 : Separates Q e f i := pre 5 (by decide)
    change Finishes Q e f i
    exact h3.finishes h5
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h6 : Finishes Q e f i := pre 6 (by decide)
    have h5 : Separates Q e f i := pre 5 (by decide)
    change Coherent Q e f i
    exact Finishes.coherent h6 h5
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h2 : LeanDrawings Q e f i := pre 2 (by decide)
    have h7 : Coherent Q e f i := pre 7 (by decide)
    change ∀ n x, Numeral Q e f (n+1) x → ¬ Origin Q x
    exact h2.positive h7
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h2 : LeanDrawings Q e f i := pre 2 (by decide)
    have h7 : Coherent Q e f i := pre 7 (by decide)
    change FiniteDrawings Q e f i
    exact h2.finite h7
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h6 : Finishes Q e f i := pre 6 (by decide)
    have h9 : FiniteDrawings Q e f i := pre 9 (by decide)
    have h3 : RapidTests Q e f i := pre 3 (by decide)
    have h7 : Coherent Q e f i := pre 7 (by decide)
    change HasPartialAxis Q e f i
    exact Finishes.partial_axis h6 h9 h3 h7
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h10 : HasPartialAxis Q e f i := pre 10 (by decide)
    have h1 : LeanPencils Q e f := pre 1 (by decide)
    have h0 : ¬ Box Q := pre 0 (by decide)
    have h4 : MeetsEdges Q e f i := pre 4 (by decide)
    change DenseAxis Q e f i
    exact h10.dense h1 h0 h4
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h3 : RapidTests Q e f i := pre 3 (by decide)
    have h5 : Separates Q e f i := pre 5 (by decide)
    have h6 : Finishes Q e f i := pre 6 (by decide)
    have h11 : DenseAxis Q e f i := pre 11 (by decide)
    change DrawingLimits Q e f i
    exact h3.full_limits h5 h6 h11
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h10 : HasPartialAxis Q e f i := pre 10 (by decide)
    have h11 : DenseAxis Q e f i := pre 11 (by decide)
    change ∃ s, AxisData Q e f s ∧ s imag=i
    exact h10.full_axis h11
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h1 : LeanPencils Q e f := pre 1 (by decide)
    have h0 : ¬ Box Q := pre 0 (by decide)
    have h13 : ∃ s, AxisData Q e f s ∧ s imag=i := pre 13 (by decide)
    change MarkedChart Q e f i
    exact h1.marked h0 h13
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h14 : MarkedChart Q e f i := pre 14 (by decide)
    change Pencils Q e f
    obtain ⟨C,rfl,rfl,_⟩ := h14
    exact chart_pencils C
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h14 : MarkedChart Q e f i := pre 14 (by decide)
    change GeometricDrawings Q e f i
    obtain ⟨C,rfl,rfl,rfl⟩ := h14
    exact chart_geometric C
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h15 : Pencils Q e f := pre 15 (by decide)
    have h16 : GeometricDrawings Q e f i := pre 16 (by decide)
    have h12 : DrawingLimits Q e f i := pre 12 (by decide)
    change Calibrates Q e f i
    exact ⟨h15,h16,h12⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h17 : Calibrates Q e f i := pre 17 (by decide)
    have h0 : ¬ Box Q := pre 0 (by decide)
    change Frame Q e f
    exact h17.frame h0
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h14 : MarkedChart Q e f i := pre 14 (by decide)
    change Nonempty (Relabel (@orthogonal 2) Q)
    obtain ⟨C,_⟩ := h14
    exact ⟨asRelabel C⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    change ∀ b, Report Q b ↔ b=fullBits
    obtain ⟨l⟩ := h19
    intro b
    exact ⟨fun hb => funext ((realization l).mp hb).2,fun he => (realization l).mpr
      ⟨rfl,fun n => congrFun he n⟩⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    have h18 : Frame Q e f := pre 18 (by decide)
    change PointLaws Q e f
    obtain ⟨l⟩ := h19
    obtain ⟨G,J,K,p⟩ := polar_operators l h18
    exact ⟨G,J,K,p,fun _ _ _ q => p.unique q,p.1.regular,p.1.two_sided⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    have h18 : Frame Q e f := pre 18 (by decide)
    change ArithmeticLaws Q e f
    obtain ⟨l⟩ := h19
    exact polar_arithmetic l h18
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    have h18 : Frame Q e f := pre 18 (by decide)
    change MetricLaws Q e f
    obtain ⟨l⟩ := h19
    exact polar_metric l h18
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    have h18 : Frame Q e f := pre 18 (by decide)
    change ∃ a b, a≠b ∧ ∀ c, Calibrates Q e f c ↔ c=a ∨ c=b
    obtain ⟨l⟩ := h19
    exact two_orientations l h18
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h21 : PointLaws Q e f := pre 21 (by decide)
    have h22 : ArithmeticLaws Q e f := pre 22 (by decide)
    have h23 : MetricLaws Q e f := pre 23 (by decide)
    have h24 : ∃ a b, a≠b ∧ ∀ c, Calibrates Q e f c ↔ c=a ∨ c=b := pre 24 (by decide)
    change Foundations Q e f
    exact ⟨h21,h22,h23,h24⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h23 : MetricLaws Q e f := pre 23 (by decide)
    change ∀ x, Radial Q e x → (¬ Origin Q x ↔ ∃ y, Inverse Q e f x y ∧ Times Q e f x y e ∧ Times Q e f y x e ∧ ∀ z, Inverse Q e f x z → z=y)
    exact h23.inverse
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h23 : MetricLaws Q e f := pre 23 (by decide)
    change ∀ x z, Pairing Q e f x x z → (Origin Q z ↔ Origin Q x)
    exact h23.anisotropy
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h23 : MetricLaws Q e f := pre 23 (by decide)
    change ∀ sign x y q t, Metric Q e f sign x y q t → Conjugate Q e f q q ∧ Conjugate Q e f t t ∧ Plus Q e f q t e
    exact h23.normalized
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    change ∀ m, Relabel (@orthogonal m) Q → m=2
    intro m r
    exact (compatible_size r).mp ((compatible_iff Q).mpr h19)
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    change ∃ k j, FromChords k j ∧ Incidence k=Q
    exact (from_chords_relation Q).mp ((admits_ground_iff Q).mpr ((compatible_iff Q).mpr h19))
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h14 : MarkedChart Q e f i := pre 14 (by decide)
    change IntegerSteps Q e f
    obtain ⟨C,rfl,rfl,_⟩ := h14
    exact chart_steps C
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h31 : IntegerSteps Q e f := pre 31 (by decide)
    change CodeAgreement Q e f
    exact compare_from_equal h31.equal_iff
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h32 : CodeAgreement Q e f := pre 32 (by decide)
    have h3 : RapidTests Q e f i := pre 3 (by decide)
    have h4 : MeetsEdges Q e f i := pre 4 (by decide)
    change PointTests Q e f i
    exact (h32.tests i).mpr ⟨h3,h4⟩
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h19 : Nonempty (Relabel (@orthogonal 2) Q) := pre 19 (by decide)
    have h18 : Frame Q e f := pre 18 (by decide)
    change ∀ sign k, SecantReadout Q e f sign k ↔ ∀ x y, SignedVolume Q e f sign x y (k x y)
    obtain ⟨l⟩ := h19
    exact secant_readout_iff l h18
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h32 : CodeAgreement Q e f := pre 32 (by decide)
    have h33 : PointTests Q e f i := pre 33 (by decide)
    change RapidTests Q e f i
    exact ((h32.tests i).mp h33).1
  refine NativeIncidenceClaims.step ?_ ?_
  · intro pre
    have h32 : CodeAgreement Q e f := pre 32 (by decide)
    have h33 : PointTests Q e f i := pre 33 (by decide)
    change MeetsEdges Q e f i
    exact ((h32.tests i).mp h33).2
  exact fun _ h => False.elim (List.not_mem_nil h)

#print axioms sound_rules
end Concise.NativeIncidenceDiagram.Journal
