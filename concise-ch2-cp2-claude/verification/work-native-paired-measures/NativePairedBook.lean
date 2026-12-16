import NativePairedSigns

/-! The two drawings at accepted levels, with actual witnesses for the supported incidence when sweep holds. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral)
open OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y z q t u v : X}

open Axis

def PairedReport (Q : X → X → Prop) (e f i : X) :=
  TotalReport Q e f i ∧
  (∀ K : X → X → X → Prop, WholeComparison K → PairedOutput K) ∧
  (∀ K L : X → X → X → Prop, WholeComparison K → FullReply K L → PairedOutput L) ∧
  ∀ K A L : X → X → X → Prop, WholeComparison K → WholeComparison A →
    ValueGraph (PositiveValues K) L → ValueGraph (PositiveValues A) L → Agree K A

theorem paired_report (h : Three Q e f i) : PairedReport Q e f i :=
  ⟨total_report h,fun _ => WholeComparison.paired,fun _ _ => WholeComparison.paired_reply,
    fun _ _ _ => WholeComparison.paired_unique⟩

def PairedLevels (Q : X → X → Prop) (e f i : X) :=
  AllDepths Q e f i (fun _ => PairedReport Q e f i)

def WithPaired (Q : X → X → Prop) (e f i : X) := Attach Q e f i (PairedLevels Q e f i)

theorem paired_justified (Q : X → X → Prop) (e f i : X) :
    Justified Q e f i (PairedLevels Q e f i) :=
  (depths_iff.mpr ((criterion Q e f i _).1.mpr (fun h _ => paired_report h))).justified

theorem paired_membership (x : X) : WithTotal Q e f i x ↔ WithPaired Q e f i x :=
  (totalBook_iff x).trans
    (((paired_justified Q e f i).2.2.1 x).trans (checked_iff x).symm).symm

theorem paired_read {n : Nat} (key : Numeral Q e f (levels Q e f i n).count x)
    (out : WithTotal Q e f i x) : PairedReport Q e f i :=
  (((paired_membership x).mp out).2 n key).read.1

theorem paired_witness (sup : SupportedTotal Q e f i) (sweep : Direction.Sweep Q e) :
    ∃ K o, ReturnsAt K e f o ∧ Equivalent Q (Links K) ∧ PairedOutput K ∧
      ∃ L, ValueGraph (PositiveValues K) L ∧ TableDrawings L ∧ Agree (Reconstruction L) K := by
  obtain ⟨⟨o,⟨K,m,u,_⟩,_⟩,_⟩ := total_levels.mp ⟨sup,sweep⟩
  have a := datum_full m.datum
  have v : ValueGraph (PositiveValues K) (fun x y q => ∃ t, PositiveValues K x y q t) :=
    .inr (fun _ _ _ => Iff.rfl)
  obtain ⟨r,_,l,_⟩ := a.paired.2.2 _ v
  exact ⟨K,o,m,u,a.paired,_,v,l,r⟩

#print axioms PairedReport
#print axioms paired_report
#print axioms PairedLevels
#print axioms WithPaired
#print axioms paired_justified
#print axioms paired_membership
#print axioms paired_read
#print axioms paired_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile
