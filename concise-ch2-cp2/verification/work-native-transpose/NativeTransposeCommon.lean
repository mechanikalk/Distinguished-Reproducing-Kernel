import NativeTransposeRepeat

/-! One shared measurement suffices to identify the reconstruction. A live fixed point is unique for given contacts and unit. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem project_iff_read : Projects K A ↔ ReadsTable A (Rebuilt K) := by
  constructor
  · rintro ⟨_,_,_,t,v⟩
    exact t.recover.reads.mpr v
  intro v
  obtain ⟨_,_,_,k⟩ := reads_datum.mp ⟨_,v⟩
  have r := transpose_model.mp k
  exact (project_rebuilt A).mpr (r.projects.mpr (r.reads.mp v))

theorem common_measurement (u : Projects K A) (v : Projects L A) :
    Agree (Rebuilt K) (Rebuilt L) :=
  (project_iff_read.mp u).unique (project_iff_read.mp v)

theorem common_fixed (u : Projects K A) (v : Projects L A)
    (h : Agree K (Rebuilt K)) (g : Agree L (Rebuilt L)) : Agree K L :=
  fun x y z => (h x y z).trans ((common_measurement u v x y z).trans (g x y z).symm)

theorem Extracts.common (h : Extracts K e f o) (g : Extracts L e i j)
    (eq : Equivalent (Touches K o) (Touches L j)) : Agree (Rebuilt K) (Rebuilt L) :=
  (h.recover.unique (g.recover.under (fun x y => (eq x y).symm))).2.1

theorem unique_measurement (u : Projects K A) :
    Projects (Rebuilt K) A ∧ Agree (Rebuilt K) (Rebuilt (Rebuilt K)) ∧
    ∀ L, Projects L A → Agree L (Rebuilt L) → Agree (Rebuilt K) L :=
  ⟨(project_rebuilt A).mp u,idempotent_rebuild K,
    fun _ v g => common_fixed ((project_rebuilt A).mp u) v (idempotent_rebuild K) g⟩

theorem null_rebuild (k : ¬ LiveReading K) : Agree K (Rebuilt K) := by
  intro x y z
  refine ⟨fun v => (k ⟨_,_,_,v⟩).elim,?_⟩
  rintro ⟨_,⟨a,_,j,t,_⟩,_⟩
  exact (k ⟨_,_,_,(t.1 j a).mpr ⟨rfl,rfl⟩ j⟩).elim

#print axioms project_iff_read
#print axioms common_measurement
#print axioms common_fixed
#print axioms Extracts.common
#print axioms unique_measurement
#print axioms null_rebuild
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
