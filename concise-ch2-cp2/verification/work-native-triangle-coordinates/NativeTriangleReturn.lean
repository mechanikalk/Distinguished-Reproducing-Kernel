import NativeTriangleKernel

/-! For a supplied table, only the unit column is calibrated. Equal probe responses extend that calibration. Radial reproduction on that column then extends to the entire table. -/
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


def CalibratedColumn (Q : X → X → Prop) (K : X → X → X → Prop) (e : X) :=
  ∀ a, Radial Q e a → ∀ z, K a e z ↔ ∃ b, Projective.plus Q e e a b ∧ Cube Q e b z

def ReproducesColumn (K : X → X → X → Prop) (e f o : X) :=
  let Q := KernelEdges K
  PlaneTests Q e f o ∧ PreservesProbes Q K ∧ CalibratedColumn Q K e ∧ PreservesUnitColumn Q K e

theorem column_value (p : Spine Q e f o) (rx : Radial Q e x) (z : X) :
    Dual Q e true x e z ↔ ∃ b, Projective.plus Q e e x b ∧ Cube Q e b z := by
  refine exists_congr fun _ => and_congr ?_ Iff.rfl
  exact ⟨fun ⟨_,k,s⟩ => pair_unique p k (p.unit_pair rx) ▸ s,
    fun g => ⟨_,p.unit_pair rx,g⟩⟩

theorem column_exact (p : Spine Q e f o) :
    PreservesProbes Q K ∧ CalibratedColumn Q K e ↔ Agree K (Dual Q e true) := by
  constructor
  · rintro ⟨g,v⟩ x y z
    obtain ⟨_,r,k,_⟩ := pair_value p x y
    have inv := dual_probes p true (fun _ _ _ => Iff.rfl)
    exact (project_label p g k).trans ((v _ r z).trans
      ((column_value p r z).symm.trans (project_label p inv k).symm))
  intro h
  exact ⟨dual_probes p true h,fun a r z => (h a e z).trans (column_value p r z)⟩

theorem transfer_column (g : Agree K L) (t : PreservesUnitColumn Q K e) :
    PreservesUnitColumn Q L e :=
  fun D d r _ _ _ _ di rx dx l =>
    (g _ _ _).mp (t D d r di rx dx ((g _ _ _).mpr l))

theorem reproduces_datum : ReproducesColumn K e f o ↔ Datum K e f o := by
  refine Iff.trans ?_ dual_tests_datum.symm
  constructor
  · rintro ⟨p,g,v,t⟩
    have eq := (column_exact p.geometry.spine).mp ⟨g,v⟩
    exact ⟨invariant_datum.mp ⟨p,column_invariance p.geometry (transfer_column eq t)⟩,eq⟩
  rintro ⟨d,k⟩
  obtain ⟨p,r⟩ := invariant_datum.mpr d
  obtain ⟨g,v⟩ := (column_exact p.geometry.spine).mpr k
  exact ⟨p,g,v,transfer_column (fun x y z => (k x y z).symm) ((column_iff p.geometry).mpr r)⟩

theorem returns_kernel (k : ReproducesColumn K e f o) : PreservesKernel (KernelEdges K) K := by
  obtain ⟨d,eq⟩ := dual_tests_datum.mp (reproduces_datum.mp k)
  have t := invariant_kernel d.1.geometry (invariant_datum.mpr d).2 true
  intro D g r
  exact ⟨g.left,g.right,fun l u z =>
    (eq _ _ _).trans (((t D g r).2.2 l u z).trans (eq _ _ _).symm)⟩

theorem symmetry_existence :
    PlaneTests Q e f o ∧ RadialInvariance Q ↔ ∃ K, Datum K e f o ∧ Equivalent Q (KernelEdges K) :=
  invariant_datum.trans tests_exist

#print axioms CalibratedColumn
#print axioms ReproducesColumn
#print axioms column_value
#print axioms column_exact
#print axioms transfer_column
#print axioms reproduces_datum
#print axioms returns_kernel
#print axioms symmetry_existence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
