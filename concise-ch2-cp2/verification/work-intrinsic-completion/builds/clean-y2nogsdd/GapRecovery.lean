import GapRealization

/- Recover the original finite and infinite support equations on the
   incidence of the table itself. Keep the two orientations explicit. -/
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

theorem realization_iff_three (r : ReturnsAt K e f o) :
    RealizesKernel (Links K) e f i K ↔ Three (Links K) e f i :=
  ⟨And.left,fun h => ⟨h,fun x y z => (exact_graph r (Q:=Links K) (fun _ _ => Iff.rfl) x y z).trans
    ((panel_of_three h).dual_iff true x y z)⟩⟩

theorem three_iff_contact (r : ReturnsAt K e f o) :
    Three (Links K) e f i ↔
    TotalSupport (Links K) e f o ∧ CoordinateRecovery (Links K) e f o i := by
  have s := r.source
  have phase := (central_image s i).trans (central_frames s i)
  constructor
  · intro h
    obtain ⟨sup,_,p,_⟩ := same_origin_support h r.spine.sweep r.spine.origin
    exact ⟨sup,phase.mp p⟩
  rintro ⟨sup,c⟩
  exact supported_total.mpr (total_levels.mpr ⟨⟨o,sup⟩,phase.mpr c⟩).1

theorem fixed_equation_iff (r : ReturnsAt K e f o) :
    let P := Links K
    InfiniteEquation (unionMeaning P e f i) ↔
      (JointSymmetry K e f ∧ Continuity.Cover P e ∧ Continuity.Filled P e ∧ PreservesTwo P e P) ∧
      CoordinateRecovery P e f o i :=
  solution_projects.trans (membership_iff.trans ((three_iff_contact r).trans
    (and_congr (support_at r) Iff.rfl)))

theorem complete_iff_fixed (r : ReturnsAt K e f o) :
    let P := Links K
    JointSymmetry K e f ∧ Continuity.Cover P e ∧ Continuity.Filled P e ∧ PreservesTwo P e P ↔
      ∃ i, InfiniteEquation (unionMeaning P e f i) := by
  constructor
  · intro c
    obtain ⟨i,h⟩ := support_realizes r ((support_at r).mpr c)
    exact ⟨i,solution_projects.mpr h.1.membership⟩
  rintro ⟨i,g⟩
  exact ((fixed_equation_iff r).mp g).1

theorem complete_pair (r : ReturnsAt K e f o)
    (c : JointSymmetry K e f ∧ Continuity.Cover (Links K) e ∧
      Continuity.Filled (Links K) e ∧ PreservesTwo (Links K) e (Links K)) :
    let P := Links K
    CentreRoots K ∧ PhaseDatum K e f o ∧
    ∃ i j, i≠j ∧ Adjoint P e f i j ∧ HalfTurn P i j ∧
      (∀ x, (Membership P e f x ↔ x=i ∨ x=j) ∧
        (InfiniteEquation (unionMeaning P e f x) ↔ x=i ∨ x=j) ∧
        (RealizesKernel P e f x K ↔ x=i ∨ x=j) ∧
        (SupportedTotal P e f x ↔ x=i ∨ x=j)) ∧
      VerifiedBit K (DirectLaws P e f i ∧ DirectLaws P e f j) ∧
      VerifiedBit K (InfiniteEquation (unionMeaning P e f i) ∧
        InfiniteEquation (unionMeaning P e f j)) ∧
      VerifiedBit K (∀ t : Prop, VerifiedBit K t ↔ t) := by
  have s := r.source
  have roots := fixed_roots s (cover_fixed c.2.1)
  obtain ⟨i,j,_,_,ne,adj,half,_,_,_,_,_,_,_,_,all,_⟩ := central_pair s roots
  have tri (x : X) : Three (Links K) e f x ↔ x=i ∨ x=j :=
    (three_iff_contact r).trans ⟨fun h => (all x).mp h.2,fun h =>
      ⟨(support_at r).mpr c,(all x).mpr h⟩⟩
  have left := (tri i).mpr (.inl rfl)
  have right := (tri j).mpr (.inr rfl)
  exact ⟨roots,(roots_phase_datum r).mp roots,i,j,ne,adj,half,fun x =>
    ⟨membership_iff.trans (tri x),solution_projects.trans (membership_iff.trans (tri x)),
      (realization_iff_three r).trans (tri x),supported_total.symm.trans (tri x)⟩,
    (s.verified _).mpr ⟨left.direct,right.direct⟩,
    (s.verified _).mpr ⟨solution_projects.mpr left.membership,solution_projects.mpr right.membership⟩,
    (s.verified _).mpr s.verified⟩

#print axioms realization_iff_three
#print axioms three_iff_contact
#print axioms fixed_equation_iff
#print axioms complete_iff_fixed
#print axioms complete_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
