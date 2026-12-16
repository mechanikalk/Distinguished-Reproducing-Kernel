import ProbeCriterion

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

namespace Probes
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- The same one-reading symmetry is available already with a central
   phase and a twin map. This direction needs no grid restoration. -/
theorem phase_reading_symmetry (s : OrbitSource K e f o) (roots : CentreRoots K)
    (twin : TwinRepresentative (Links K) e f) :
    OneReading (Links K) e f o (RowQuadrance (Links K) e f o) := by
  have h := s.diagonal.tests.1.geometry
  have p := h.spine
  have c : Abelian (Links K) e f := s.diagonal.order
  have phase := (centre_roots_iff s).mp roots
  obtain ⟨_,i,gen⟩ := phase_tests_iff.mp phase
  obtain ⟨j,a,b,d⟩ := (phase_image_iff p h.anchor).mp ((phase_tests_generator phase).mp gen)
  obtain ⟨u,inj,onto,uf,act⟩ := twin
  let r : NativeIncidenceDiagram.Relabel (Links K) (Links K) :=
    ⟨u,inj,onto,fun x y => (act x).respects p c (act y)⟩
  have ue := adjoint_unique p ((act e).axis p (.inl rfl)) (adjoint_unit p)
  have ui := adjoint_unique p ((act i).axis p a.radial) a
  refine ⟨r,ue,uf,⟨i,fun eq => phase_distinct p h.anchor a b d (Eq.trans (Eq.symm eq) ui)⟩,?_⟩
  intro x rx
  have y := (act x).axis p rx
  have g : RowGraph (Links K) e f o (RowQuadrance (Links K) e f o) := .inl fun _ _ _ => Iff.rfl
  exact ((marks_adjoint h g c rx y.1).mpr (.inr y)).1

theorem same_table_values {F : X → X → X} {J : Y → Y → Y}
    (a : Tested F) (b : Tested J) :
    ∃ G : X → Y → Prop, (∀ x, ∃ p, G x p) ∧ (∀ p, ∃ x, G x p) ∧
      ∀ x y p q, G x p → G y q →
        (∀ z t, G z t → (F x y=z ↔ J p q=t)) ∧
        G (F x y) (J p q) ∧
        (∀ z, G z (J p q) → z=F x y) ∧ ∀ t, G (F x y) t → t=J p q := by
  obtain ⟨fa,wa⟩ := (intrinsic_criterion F).mp a
  obtain ⟨jb,wb⟩ := (intrinsic_criterion J).mp b
  obtain ⟨G,lft,rgt,all⟩ := compact_unique fa wa jb wb
  refine ⟨G,lft,rgt,?_⟩
  intro x y p q xp yq
  have g (z t) (v : G z t) : F x y=z ↔ J p q=t := all _ _ _ _ _ _ xp yq v
  obtain ⟨t,ft⟩ := lft (F x y)
  exact ⟨g,((g _ _ ft).mp rfl).symm ▸ ft,fun z hz => ((g z _ hz).mpr rfl).symm,
    fun v hv => ((g _ v hv).mp rfl).symm⟩

#print axioms phase_reading_symmetry
#print axioms same_table_values
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
