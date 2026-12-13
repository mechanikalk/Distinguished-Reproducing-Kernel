import NativeHomogeneousCalibrate

/-! The column index is a reading of the origin row. The return test first forces its uniqueness and only then identifies the entire supplied table. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem observed_origin (l : Local K) (ho : Origin (KernelEdges K) o) :
    OriginReading K o o z ↔ ConstantRow K o z := by
  constructor
  · rintro ⟨⟨v,c⟩,h⟩ y
    exact (l.2 _ v y (.inl ho) _).mp (h _ c)
  exact fun r => ⟨⟨z,r⟩,fun v _ => r v⟩

theorem observed_at (h : ∀ v, ConstantRow K o v ↔ v=e) (x z : X) :
    OriginReading K o x z ↔ K x e z := by
  have he := (h e).mpr rfl
  exact ⟨fun r => r.2 e he,fun k => ⟨⟨e,he⟩,fun v t => ((h v).mp t).symm ▸ k⟩⟩

theorem HomogeneousTest.tests (h : HomogeneousTest K e f o) :
    DualTests (KernelEdges K) e f o :=
  raw_tests h.1 (h.2.2.feedback h.2.1 h.1.1)

theorem HomogeneousTest.unit (h : HomogeneousTest K e f o) (v : X) :
    ConstantRow K o v ↔ v=e := by
  have p := h.tests.1.geometry.spine
  have pin := (raw_pin h.1 (h.2.2.feedback h.2.1 h.1.1)).2
  refine (observed_origin h.2.1 p.origin).symm.trans ((h.2.2 o (zero_axis p.origin) v).trans ?_)
  exact ⟨origin_displaced p (frame_abelian p pin),fun eq => eq.symm ▸ h.1.self⟩

theorem HomogeneousTest.calibrate (h : HomogeneousTest K e f o) :
    CalibratedColumn (KernelEdges K) K e := by
  have p := h.tests.1.geometry.spine
  have pin := (raw_pin h.1 (h.2.2.feedback h.2.1 h.1.1)).2
  intro x rx z
  exact (observed_at h.unit x z).symm.trans ((h.2.2 x rx z).trans
    ((displaced_iff p (frame_abelian p pin) rx z).trans (column_value p rx z)))

theorem HomogeneousTest.datum (h : HomogeneousTest K e f o) : Datum K e f o := by
  have p := h.tests.1.geometry.spine
  exact dual_tests_datum.mpr ⟨h.tests,
    (column_exact p).mp ⟨(ProjectiveBalance.local_iff p).mp h.2.1,h.calibrate⟩⟩

theorem homogeneous_iff : HomogeneousTest K e f o ↔ Datum K e f o := by
  refine ⟨HomogeneousTest.datum,fun d => ?_⟩
  obtain ⟨p,a,c,k⟩ := datum_iff.mp d
  have u (v : X) : ConstantRow K o v ↔ v=e :=
    ⟨fun r => (read_unit p a c true k v).mp ⟨o,r⟩,fun eq => eq.symm ▸
      (show ConstantRow K o e from fun y => (k o y e).mpr (origin_const p y))⟩
  refine ⟨loose_of_plane (plane_tests (spine_geometry p a)),
    (ProjectiveBalance.local_iff p).mpr (dual_probes p true k),fun x rx z => ?_⟩
  exact (observed_at u x z).trans ((k x e z).trans (displaced_iff p c rx z).symm)

theorem homogeneous_exists :
    LoosePlane Q e f o ∧ RawReturn Q e f o ↔
      ∃ K, HomogeneousTest K e f o ∧ Equivalent Q (KernelEdges K) :=
  raw_iff.trans (tests_exist.trans (exists_congr fun _ => and_congr homogeneous_iff.symm Iff.rfl))

theorem homogeneous_returns (h : HomogeneousTest K e f o) :
    ReproducesColumn K e f o ∧ PreservesKernel (KernelEdges K) K :=
  let r := reproduces_datum.mpr h.datum
  ⟨r,returns_kernel r⟩

#print axioms observed_origin
#print axioms observed_at
#print axioms HomogeneousTest.tests
#print axioms HomogeneousTest.unit
#print axioms HomogeneousTest.calibrate
#print axioms HomogeneousTest.datum
#print axioms homogeneous_iff
#print axioms homogeneous_exists
#print axioms homogeneous_returns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
