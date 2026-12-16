import NativeBasisSolution

/-! Combine geometric reconstruction with the exact earlier closure.
Both compact measurements return the actual comparison table at the
observed sign. In the other direction either full measurement suffices. -/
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

open Flow (Contact Channel Arithmetic UnitMark Decodes Signed)
open Projective (quadrance spread)
variable {A K : X → X → X → Prop}


theorem combine : CenteredTable K ↔ Table K ∧ ProjectiveTable K := by
  refine ⟨fun t => ⟨t.1,t.projective⟩,?_⟩
  rintro ⟨t,_,_,_,k,c⟩
  exact ⟨t,fun o e row => ((k.unit e).mp ⟨o,row⟩).symm ▸ c⟩

theorem Measured.solution (m : Measured Q e f i o A) :
    SupportedBasis Q e f i ∧ Bootstrap Q e f ∧
    Flow.Decodes Q e A ∧ Flow.Arithmetic Q e A ∧
    (Flow.IsQuadrance A ↔ Agree A (quadrance Q e true)) ∧
    (¬ Flow.IsQuadrance A ↔ Agree A (spread Q e true)) ∧
    SupportedBasis (Flow.Contact A) e f i ∧
    Bootstrap (Flow.Contact A) e f ∧ Sparse A e f i o ∧
    (∀ b, CenteredTable (Flow.Signed A b) ∧ (Pole (Flow.Signed A b) ↔ b=false)) ∧
    AllOrbits (Flow.Signed A true) := by
  have h := m.inputs
  have r := m.reached
  obtain ⟨d,_,qu,sp⟩ := Flow.channel_recovery h r m.channel
  have ar := Flow.arithmetic d.contact d.unit
  have kernel : RealizesKernel Q e f i (Flow.Signed A true) :=
    ⟨h,fun x y z => (ar.signed true x y z).trans ((panel_of_three h).dual_iff true x y z)⟩
  exact ⟨supported_basis.mp h,direct m,d,ar,qu,sp,supported_basis.mp m.feedback.inputs,
    direct m.feedback,m.sparse,fun b => ⟨centered_dual h r b (ar.signed b),
      (complete_of_dual h b (ar.signed b)).2⟩,(reach_iff kernel).mpr r⟩

theorem CenteredTable.solution (k : CenteredTable K) :
    ∃ e f i o b, let Q := TableEdges K
      SupportedBasis Q e f i ∧ Intrinsic Q e f i ∧ Origin Q o ∧
      Agree K (Recompute K) ∧ (Pole K ↔ b=false) ∧
      Agree K (Kernel (Projective.metric Q e true) b) ∧ Bootstrap Q e f ∧
      Projective.CompleteReadings Q e ∧
      (∀ A, Channel Q e A → RecognizedReading A ∧ Measured Q e f i o A ∧
        Flow.Arithmetic Q e A ∧ Agree K (Flow.Signed A b) ∧
        SupportedBasis (Flow.Contact A) e f i ∧ Bootstrap (Flow.Contact A) e f) ∧
      (¬ Pole K → AllOrbits K ∧ MatchingSamples K ∧
        ∀ x y, (∃ S, TableAction K S ∧ S x y) ↔ Matched K x y) := by
  obtain ⟨e,f,i,b,c,t,a,sign,eq⟩ := k.output
  have h := c.inputs
  have r := (centered_reached h).mp t
  have ar := Basis.bootstrap c.geometry t
  obtain ⟨o,ho⟩ := c.geometry.tests.origin
  refine ⟨e,f,i,o,b,supported_basis.mp h,c,ho,a.again,sign,
    fun x y z => (eq x y z).trans (ar.decoded.dual b x y z).symm,ar,
    (Projective.complete_iff h).mpr ar.clean,?_,?_⟩
  · intro A chan
    have m := measured_iff.mpr ⟨h,r,ho,chan⟩
    obtain ⟨_,_,_,ops,_,_,sup,ret,_⟩ := m.solution
    exact ⟨⟨e,f,i,o,m.feedback⟩,m,ops,fun x y z =>
      (eq x y z).trans (ops.signed b x y z).symm,sup,ret⟩
  · intro compact
    have yes : b=true := by
      cases b
      · exact False.elim (compact (sign.mpr rfl))
      · rfl
    subst b
    have g : RealizesKernel (TableEdges K) e f i K :=
      ⟨h,fun x y z => (eq x y z).trans (c.basic.panel.dual_iff true x y z)⟩
    obtain ⟨all,matchesK,_,exactly⟩ := Flow.motions g r
    exact ⟨all,matchesK,exactly⟩

theorem exact_table : CenteredTable K ↔
    ∃ e f i o b, let Q := TableEdges K
      Measured Q e f i o (spread Q e true) ∧
      SupportedBasis Q e f i ∧ Agree K (Flow.Signed (spread Q e true) b) := by
  constructor
  · intro k
    obtain ⟨e,f,i,o,b,sup,_,_,_,_,_,_,_,all,_⟩ := k.solution
    obtain ⟨_,m,_,d,_⟩ := all _ (spr _ _)
    exact ⟨e,f,i,o,b,m,sup,d⟩
  · rintro ⟨_,_,_,_,_,m,_,d⟩
    exact signed_of_reading m _ d

#print axioms combine
#print axioms Measured.solution
#print axioms CenteredTable.solution
#print axioms exact_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Basis
