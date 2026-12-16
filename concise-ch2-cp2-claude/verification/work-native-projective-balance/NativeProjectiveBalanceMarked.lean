import NativeProjectiveBalanceGap

/-! The unit diagonal selects a unique mark distinct from the origin and the unit. Any predicate containing all output labels also contains an unmarked label. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop}

theorem distinct_reference (d : Datum K e f o) (k : K e e z) : z≠o ∧ z≠e := by
  have m := datum_sound d
  refine ⟨?_,(pencil_data_iff.mpr d).candidate.1.nonempty k⟩
  intro eq
  exact clean m.spine m.anchor e ⟨o,e,eq ▸ k,m.row⟩

theorem unique_reference (d : Datum K e f o) :
    ∃ z, K e e z ∧ z≠o ∧ z≠e ∧ ∀ w, K e e w → w=z := by
  obtain ⟨z,k⟩ := d.2.1 e e
  obtain ⟨no,ne⟩ := distinct_reference d k
  exact ⟨z,k,no,ne,fun w h => (datum_sound d).functional e e w z h k⟩

theorem mandatory_labels (d : Datum K e f o) (B : X → Prop) (h : ∀ x y z, K x y z → B z) :
    B o ∧ B e ∧ ∃ z, B z ∧ K e e z ∧ z≠o ∧ z≠e ∧
      ∃ w, B w ∧ ¬ Projective.Mark (KernelEdges K) e w := by
  have m := datum_sound d
  obtain ⟨a,_,v,_,g,row⟩ := m.1.1.meeting
  have bo : B o := (m.constant _ row).1 ▸ h a e v g
  obtain ⟨z,k,no,ne,_⟩ := unique_reference d
  obtain ⟨x,w,_,n,nm⟩ := negative_label d
  exact ⟨bo,h o e e (m.row e),z,h e e z k,k,no,ne,w,h x e w n,nm⟩

#print axioms distinct_reference
#print axioms unique_reference
#print axioms mandatory_labels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
