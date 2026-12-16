import ReadingActions
import ReadingPair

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

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (Relabel)

/- A self-transpose unit row would make every coordinate its own adjoint.
   Even agreement at one shared label for each radial entry is too much. -/
theorem unit_asymmetric (h : FactorGeometry Q e f o) (g : RowGraph Q e f o A)
    (ab : Abelian Q e f) (d : Distinguishes Q e A) (motion : MovesFrame Q e f) :
    ¬ (∀ x, Radial Q e x → ∃ z, Dual Q e true e x z ∧ Dual Q e true x e z) := by
  intro same
  have p := h.spine
  have idb : Bridge Q Q Eq :=
    ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun a b => a ▸ b ▸ Iff.rfl⟩
  have row : SharesRow (Dual Q e true) Q Eq e e := by
    rintro x _ rx rfl
    exact same x rx
  obtain ⟨r,i,_,_,ri,ne,twin,_⟩ := two_frame_actions h g ab d motion
  have fixed := shared_adjoint p h.anchor idb (Eq.refl e) row ri (Eq.refl i) (p.unit_pair ri)
  have eq := adjoint_unique p ((twin i).axis p ri) fixed
  apply ne
  rw [eq]
  exact fun _ => Iff.rfl

/- The alternatives can be told apart on the original table. Agreement
   keeps the output literally fixed. Labels are never renamed or rescaled. -/
theorem ordered_actions (r : ReturnsAt K e f o) (g : RowGraph (Links K) e f o A)
    (d : Distinguishes (Links K) e A) (motion : MovesFrame (Links K) e f) :
    let P := Links K
    (∃ u : Relabel P P, u.send e=e ∧ u.send f=f ∧ (∃ z, u.send z≠z) ∧
      ∀ x y z, K x y z ↔ K (u.send y) (u.send x) z) ∧
    ∀ u : Relabel P P, u.send e=e → u.send f=f →
      ((∀ x y z, K x y z ↔ K (u.send x) (u.send y) z) ↔ ∀ x, SameRow P x (u.send x)) ∧
      ((∀ x y z, K x y z ↔ K (u.send y) (u.send x) z) ↔ ∃ x, u.send x≠x) := by
  intro P
  have h := r.source.diagonal.tests.1.geometry
  have p := h.spine
  have ab : Abelian P e f := r.source.diagonal.order
  have eq : Agree K (Dual P e true) := exact_graph r (fun _ _ => Iff.rfl)
  have forbid (symm : ∀ x y z, K x y z → K y x z) : False := by
    apply unit_asymmetric h g ab d motion
    intro x rx
    obtain ⟨z,_,v,_⟩ := compact_value p e x
    exact ⟨z,v,(eq _ _ _).mp (symm _ _ _ ((eq _ _ _).mpr v))⟩
  have flip (u : Relabel P P) (ue : u.send e=e) (uf : u.send f=f)
      (m : ∃ x, u.send x≠x) (x y z : X) : K x y z ↔ K (u.send y) (u.send x) z := by
    have t := motion_twin h g ab ue uf (pinned_real h g d u ue) m
    exact (eq _ _ _).trans ((twin_dual_flip p ab (t x) (t y) true z).trans (eq _ _ _).symm)
  obtain ⟨w,i,we,wf,ri,diff,_,all⟩ := two_frame_actions h g ab d motion
  have ne : w.send i≠i := by
    intro a
    apply diff
    rw [a]
    exact fun _ => Iff.rfl
  refine ⟨⟨w,we,wf,⟨_,ne⟩,flip w we wf ⟨_,ne⟩⟩,?_⟩
  intro u ue uf
  have keep (same : ∀ x, SameRow P x (u.send x)) (x y z : X) :
      K x y z ↔ K (u.send x) (u.send y) z :=
    (eq _ _ _).trans ((row_dual p (same x) (same y) true z).trans (eq _ _ _).symm)
  have cases' : (∀ x, SameRow P x (u.send x)) ∨ ∃ x, u.send x≠x := by
    rcases all u ue uf with ⟨_,a⟩|⟨a,_⟩
    · exact .inl a
    exact .inr ⟨i,fun fix => ne ((a i ri).symm.trans fix)⟩
  refine ⟨⟨?_,keep⟩,⟨?_,flip u ue uf⟩⟩
  · intro v
    exact cases'.resolve_right fun m =>
      forbid fun x y z a => (v y x z).mpr ((flip u ue uf m x y z).mp a)
  intro v
  exact cases'.resolve_left fun s =>
    forbid fun x y z a => (keep s y x z).mpr ((v x y z).mp a)

#print axioms unit_asymmetric
#print axioms ordered_actions
end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
