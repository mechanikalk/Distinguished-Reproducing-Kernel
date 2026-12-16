import GapContact
import GapProjection

/- Exact criterion for the earlier complete realization predicate on
   an arbitrary table. Eliminate even the choice of incidence relation. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

theorem realization_marks (w : WholeComparison K) (g : RealizesKernel Q e f i K) :
    ∃ o, ReturnsAt K e f o ∧ TotalSupport (Links K) e f o := by
  obtain ⟨_,_,o,r⟩ := comparison_one.mp w
  have eq := realizes_links g
  have sw := trials_unmarked_sweep g.1 eq r.1.2.1 r.1.2.2.1 r.1.2.2.2.1
  have m := (realized_iff g).mpr ⟨(eq.origin o).mpr r.1.2.1,sw⟩
  have t := transfer_three g.1 eq
  exact ⟨o,m,(same_origin_support t m.spine.sweep m.spine.origin).1⟩

theorem support_realizes (r : ReturnsAt K e f o) (s : TotalSupport (Links K) e f o) :
    ∃ i, RealizesKernel (Links K) e f i K := by
  obtain ⟨i,t,_⟩ := total_exists.mpr ⟨o,s⟩
  have h := supported_total.mpr t
  exact ⟨i,h,fun x y z => (exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl) x y z).trans
    ((panel_of_three h).dual_iff true x y z)⟩

theorem realization_at (r : ReturnsAt K e f o) :
    (∃ Q i, RealizesKernel Q e f i K) ↔ TotalSupport (Links K) e f o := by
  constructor
  · rintro ⟨Q,i,g⟩
    obtain ⟨k,t,s⟩ := realization_marks (datum_full r.datum) g
    obtain rfl := r.spine.pin t.spine.origin
    exact s
  exact fun s => ⟨_,support_realizes r s⟩

theorem support_at (r : ReturnsAt K e f o) :
    let P := Links K
    TotalSupport P e f o ↔ JointSymmetry K e f ∧ Continuity.Cover P e ∧
      Continuity.Filled P e ∧ PreservesTwo P e P := by
  have d := r.source.diagonal.tests
  have eq : Equivalent (Links K) (Links K) := fun _ _ => Iff.rfl
  constructor
  · intro s
    obtain ⟨_,twin,cov,fill,_⟩ := total_support_iff_no_huge.mp s
    have m := twin_mobile d twin
    have a := (sight_limit d cov twin).mpr s.2.2
    exact ⟨(tested_joint_iff r eq cov).mpr twin,cov,fill,(feedback_iff m).mp a |>.2⟩
  rintro ⟨sym,cov,fill,keep⟩
  have twin := (tested_joint_iff r eq cov).mp sym
  have m := twin_mobile d twin
  exact ⟨⟨K,r,eq,sym⟩,cov,(sight_limit d cov twin).mp ((feedback_iff m).mpr ⟨fill,keep⟩)⟩

theorem realization_criterion (w : WholeComparison K) :
    (∃ Q e f i, RealizesKernel Q e f i K) ↔
    let P := Links K
    ∃ e f o, ReturnsAt K e f o ∧ JointSymmetry K e f ∧ Continuity.Cover P e ∧
      Continuity.Filled P e ∧ PreservesTwo P e P := by
  constructor
  · rintro ⟨Q,e,f,i,g⟩
    obtain ⟨o,r,s⟩ := realization_marks w g
    exact ⟨e,f,o,r,(support_at r).mp s⟩
  rintro ⟨e,f,o,r,s⟩
  obtain ⟨i,g⟩ := support_realizes r ((support_at r).mpr s)
  exact ⟨_,e,f,i,g⟩

#print axioms realization_marks
#print axioms support_realizes
#print axioms realization_at
#print axioms support_at
#print axioms realization_criterion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
