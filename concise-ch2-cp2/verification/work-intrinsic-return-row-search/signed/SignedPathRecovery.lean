import SignedPathOrder
import SignedRevisitReturn
import ReturnOrbitSignGlobal
import ScriptSignPolar

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- Under a marked return, closing paths recovers the axis criterion
    without a choice of probes in the statement. -/
theorem hs_path_axis (r : ReturnsAt K e f o) :
    hs_path_return K ↔ hs_axis_closure (Links K) e :=
  (hs_path_full r).trans (hs_heat_full r).symm

theorem hs_path_products (r : ReturnsAt K e f o) :
    hs_path_return K ↔
      (∃ d, ordered_products r.spine d) ∧ ∀ x, ∃ w, Temperature.Response K e f x 3 2 w :=
  (hs_path_axis r).trans (hs_heat_products r)

theorem hs_path_pair (r : ReturnsAt K e f o) :
    hs_path_return K ↔ rax_solution (Links K) e K (hs_dual K) :=
  (hs_path_axis r).trans (hs_heat_pair r)

/-- The path test itself has no freshness clause. A return satisfying it
    supplies simultaneous storage beyond any given finite state. -/
theorem hs_path_growth (r : ReturnsAt K e f o) :
    hs_path_return K ↔
      ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, cl_larger K S T :=
  (hs_path_full r).trans (cl_finite_iff r)

/-- Every nonblank middle point allows a replacement beyond the old
    points and their outputs. Both signed tables agree on the new
    label pair for every central motion of the original table. -/
theorem hs_path_fresh (r : ReturnsAt K e f o) (test : hs_path_return K)
    {S : X → Prop} (fs : Batch S) (live : ¬ Origin (Links K) b)
    (ab : K a b x) (bc : K b c y) :
    ∃ d u v, K d b u ∧ K b d v ∧
      (∀ w, Growth.Step K S w → ¬ SameRow (Links K) d w) ∧
      ∀ M, CentralMotion K M → ∀ j k, M y j → M v k → ∀ z,
        (K x j z ↔ K u k z) ∧ (hs_dual K x j z ↔ hs_dual K u k z) := by
  obtain ⟨d,u,v,db,bd,same,out⟩ := cl_close r ((hs_path_full r).mp test) live ab bc
    (Release.finite_next r fs)
  have second := (hs_group_duality (hs_heat_faces r ((hs_path_axis r).mp test))).1
  refine ⟨d,u,v,db,bd,out,?_⟩
  intro M g j k yj vk z
  obtain ⟨first,other⟩ := ro_sign_labels (nx_partner r) (hs_path_move r same g yj vk) z
  exact ⟨first,(second x j z).trans (other.trans (second u k z).symm)⟩

/-- The response condition provides a central motion placing the given
    comparison on the self-adjoint line. This includes a zero pairing. -/
theorem hs_path_normalize (r : ReturnsAt K e f o)
    (heat : ∀ w, ∃ t, Temperature.Response K e f w 3 2 t) (x y : X) :
    ∃ M j d, CentralMotion K M ∧ M y j ∧
      Projective.pairing (Links K) e x j d ∧ Projective.pairing (Links K) e j x d := by
  have p := r.spine
  have ab : Abelian (Links K) e f := (Release.geometry r).2.2.1
  obtain ⟨a,ra,yx,_⟩ := pair_value p y x
  obtain ⟨w,d,⟨b,wb,mul⟩,sd,wd⟩ :=
    script_sign_polar r ((positive_ladder_iff r).mpr heat) a ra
  have fixed := norm_square_fixed p sd
  have unit : UnitFactor (Links K) e f b := ⟨w,wb.reverse p,ab mul⟩
  have g := ordered_central_scale r unit
  obtain ⟨j,yj⟩ := g.1.1 y
  obtain ⟨t,ba⟩ := p.product wb.1 ra
  have td := p.incidence.rays.single (p.associate (ab mul) wd ba) (p.unit_left fixed.1)
  have jx := scale_pairing_left p yj yx (show NativeIncidencePlane.Times (Links K) e f b a d from td ▸ ba)
  obtain ⟨i,_,xj,_⟩ := pair_value p x j
  have eq := adjoint_unique p (pair_hermitian p jx xj) fixed
  exact ⟨_,j,d,g,yj,eq ▸ xj,jx⟩

/-- A particular successful replacement preserves both ordered
    comparisons on both returned faces. No replacement is reselected. -/
theorem hs_path_witness (r : ReturnsAt K e f o) (paths : hs_path_return K)
    (test : ∀ D, CentralMotion K D →
      ∃ i l t, D y i ∧ D v l ∧ K x i t ∧ K u l t) (z : X) :
    (K x y z ↔ K u v z) ∧ (K y x z ↔ K v u z) ∧
    (hs_dual K x y z ↔ hs_dual K u v z) ∧ (hs_dual K y x z ↔ hs_dual K v u z) := by
  have same := (hs_path_exact r).mp test
  have second := (hs_group_duality (hs_heat_faces r ((hs_path_axis r).mp paths))).1
  have a := ro_sign_labels (nx_partner r) same z
  have b := ro_sign_labels (nx_partner r) (ro_sign_flip r.spine same) z
  exact ⟨a.1,b.1,(second x y z).trans (a.2.trans (second u v z).symm),
    (second y x z).trans (b.2.trans (second v u z).symm)⟩

#print axioms hs_path_axis
#print axioms hs_path_products
#print axioms hs_path_pair
#print axioms hs_path_growth
#print axioms hs_path_fresh
#print axioms hs_path_normalize
#print axioms hs_path_witness
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
