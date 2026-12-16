import ReturnEntryFaces

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable {L : X → X → X → Prop}

/-- The name of a nonempty level set is determined by the set itself. -/
theorem ent_level_pin (h : cpx_base Q e o M) (hit : P x y)
    (level : ∀ i j, P i j ↔ ent_kernel Q e i j a) :
    ∀ t, (∀ i j, P i j ↔ ent_kernel Q e i j t) ↔ t=a := by
  intro t
  exact ⟨fun read => ent_unique h ((read x y).mp hit) ((level x y).mp hit),
    fun eq => eq.symm ▸ level⟩

/-- The two incidence tables are distinct, disjoint level sets of
one normalized comparison. The levels are the reference and its
intrinsic additive opposite. Each level is uniquely determined by
its incidence table. -/
theorem ent_levels (s : rf_solution Q e K L) (zero : Origin Q o) :
    ∃ a, Radial Q e a ∧ a ≠ o ∧ a ≠ e ∧ po_neg Q o e a ∧
      (∀ t, po_neg Q o e t ↔ t=a) ∧
      (∀ x y, Links K x y ↔ ent_kernel Q e x y a) ∧
      (∀ x y, Links L x y ↔ ent_kernel Q e x y e) ∧
      (∀ t, (∀ x y, Links K x y ↔ ent_kernel Q e x y t) ↔ t=a) ∧
      (∀ t, (∀ x y, Links L x y ↔ ent_kernel Q e x y t) ↔ t=e) ∧
      ∀ x y, Links K x y → ¬ Links L x y := by
  obtain ⟨_,_,_,w,M,D,N,h,d,g,k,l,_,b,_⟩ := oc_again s
  have seed := (oc_source h).2.2.2
  have eq := ((cf_empty seed).2 o).mp zero
  subst w
  have base := (cpx_marked.mpr h).1
  have plain := (cpx_marked.mpr (oc_backward (cf_plain g.1))).1
  have other := (cpx_marked.mpr b).1
  have ng := (cf_opposite seed).1
  obtain ⟨a,neg,ea⟩ := cf_calibrated g.1
  have back : po_neg Q o e a := (mi_sum base.1 d).mp neg
  obtain ⟨_,ne,axis,_⟩ := ent_facts base
  have ra := co_radial axis ne (ng.1.aligned back)
  have rp := (lm_twist_ray base.1 d).mpr ra
  have ao : a ≠ o := fun eq => (ent_facts plain).1 e (eq ▸ plain.1 _ _ ea)
  have ae : a ≠ e := fun eq =>
    mt_clean g.1.1 g.1.2.1 g.1.2.2.1 g.1.2.2.2 e (eq ▸ ea)
  have left (x y : X) : Links K x y ↔ ent_kernel Q e x y a := by
    apply (k x y).symm.trans
    apply Iff.trans _ (ent_twist_kernel base d g.1)
    exact ⟨fun xy => ⟨rp,(ent_cell plain xy).mpr ea⟩,fun h => (ent_forget h.2).mpr ea⟩
  have ee := (l e e).mp (cf_calibrated g.1)
  have right (x y : X) : Links L x y ↔ ent_kernel Q e x y e := by
    apply Iff.trans _ ((ent_both s).2 x y e)
    exact ⟨fun xy => ⟨.inl rfl,(ent_cell other xy).mpr ee⟩,fun h => (ent_forget h.2).mpr ee⟩
  have pin := ((axis a ra).resolve_left ao).2
  exact ⟨a,ra,ao,ae,back,fun t => ⟨fun u => pin _ (sc_row ng back u),fun te => te.symm ▸ back⟩,
    left,right,ent_level_pin base ((k e a).mp ea) left,ent_level_pin base ee right,
    fun x y p q => ae (ent_unique base ((left x y).mp p) ((right x y).mp q))⟩

theorem ent_face_levels (h : ent_frame Q e o M) (ok : ent_datum Q) :
    let K := Dual Q e true
    let L := Dual Q e false
    ∃ a, Radial Q e a ∧ a ≠ o ∧ a ≠ e ∧ po_neg Q o e a ∧
      (∀ t, po_neg Q o e t ↔ t=a) ∧
      (∀ x y, Links K x y ↔ ent_kernel Q e x y a) ∧
      (∀ x y, Links L x y ↔ ent_kernel Q e x y e) ∧
      (∀ t, (∀ x y, Links K x y ↔ ent_kernel Q e x y t) ↔ t=a) ∧
      (∀ t, (∀ x y, Links L x y ↔ ent_kernel Q e x y t) ↔ t=e) ∧
      ∀ x y, Links K x y → ¬ Links L x y :=
  ent_levels (ent_equation.mpr ⟨⟨ok,o,M,h⟩,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩)
    (ent_facts (ent_marked.mp h).1).1
#print axioms ent_level_pin
#print axioms ent_levels
#print axioms ent_face_levels
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
