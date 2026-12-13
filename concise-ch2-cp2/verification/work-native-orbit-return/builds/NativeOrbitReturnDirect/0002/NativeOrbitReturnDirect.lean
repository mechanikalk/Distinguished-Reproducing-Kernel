import NativeOrbitReturnInverse

/-! Direct construction on the incident chart. The comparison with the signed compact graph and the choice of degree are separate. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

def DirectMeasurements (Q : X → X → Prop) (e f o : X) :=
  (∀ x y, (∃ s, RaySpread Q e x y s) ↔ (¬ Origin Q x) ∧ ¬ Origin Q y) ∧
  (∀ x y s t, RayReading Q e x y s t →
    RayReading Q e y x s t ∧ (Origin Q s ↔ Aligned Q y x) ∧ (s=e ↔ Silent Q x y) ∧
    (∀ z, ¬ Origin Q z → Aligned Q x z → RayReading Q e z y s t) ∧
    ∀ u v, RayReading Q e x y u v → s=u ∧ t=v) ∧
  (∀ x y, AxisValue Q e (SideQuadrance Q e x y) ∧ ∀ a, SideQuadrance Q e x y a →
    SideQuadrance Q e y x a ∧ (a=o ↔ SameRow Q x y)) ∧
  (∀ x y z, ((∃ s t, VertexReading Q e x y z s t) ↔ ¬ SameRow Q x y ∧ ¬ SameRow Q x z) ∧
    ∀ s t u v, VertexReading Q e x y z s t → VertexReading Q e x y z u v → s=u ∧ t=v) ∧
  (∀ x y z s t u v b d, VertexReading Q e x y z s t → VertexReading Q e y x z u v →
    SideQuadrance Q e x z b → SideQuadrance Q e y z d →
    ∃ h, Times Q e f s b h ∧ Times Q e f u d h) ∧
  ∀ x y z t a b d, VertexReading Q e x y z e t → SideQuadrance Q e x y a →
    SideQuadrance Q e x z b → SideQuadrance Q e y z d → Plus Q e f a b d

def DirectOperations (Q : X → X → Prop) (e f : X) :=
  ShearArithmetic Q e f ∧
  (∀ n, (∃ a b, SideGap Q e a b n) ↔ Adjoint Q e f n n) ∧
  (∀ a b z, PerpendicularSum Q e a b z ↔
    SquareValue Q e f a ∧ SquareValue Q e f b ∧ Plus Q e f a b z) ∧
  (∀ a b z, ScaledProduct Q e a b z ↔
    SquareValue Q e f a ∧ SquareValue Q e f b ∧ Times Q e f a b z) ∧
  (∀ x y z, SideAdd Q e x y z ↔ Adjoint Q e f x x ∧ Adjoint Q e f y y ∧ Plus Q e f x y z) ∧
  ∀ x y z, SideMul Q e x y z ↔ Adjoint Q e f x x ∧ Adjoint Q e f y y ∧ Times Q e f x y z

theorem OrbitSource.measurements (h : OrbitSource K e f o) : DirectMeasurements (Links K) e f o := by
  have d := h.diagonal
  have p := d.1.spine
  have a := d.1.contact
  have c : Abelian (Links K) e f := d.order
  have zero (q : X) : q=o ↔ Origin (Links K) q := ⟨fun eq => eq.symm ▸ p.origin,p.pin⟩
  exact ⟨ray_domain p,fun _ _ _ _ g => ⟨ray_flip p c g,ray_zero_iff p a c g,
    (ray_perpendicular p g).2,fun _ => ray_change p c g,fun _ _ => ray_single p g⟩,
    fun x y => ⟨side_unique p x y,fun q g => ⟨(side_reverse p).mp g,
      (zero q).trans (side_zero p g)⟩⟩,
    fun x y z => ⟨vertex_domain p x y z,fun _ _ _ _ => vertex_single p c⟩,
    fun _ _ _ _ _ _ _ _ _ => vertex_spread_law p c,
    fun _ _ _ _ _ _ _ => vertex_pythagoras p⟩

theorem OrbitSource.operations (h : OrbitSource K e f o) : DirectOperations (Links K) e f := by
  have d := h.diagonal
  have p := d.1.spine
  have a := d.1.contact
  have c : Abelian (Links K) e f := d.order
  exact ⟨shear_arithmetic p a c,side_present p a,perpendicular_sum p a,
    scaled_product p a c,side_add p a,side_mul p a c⟩

theorem direct_recovery (p : ProbeFrame K e f o) (sep : OrbitSeparated K e)
    (thin : Thin (Links K)) (g : PathEquation K e f o (K e e)) :
    DirectMeasurements (Links K) e f o ∧ DirectOperations (Links K) e f ∧
    ∀ x y, SymmetryInverse K e x y ↔ SymmetryProduct K e o x y e := by
  have h := orbit_source_iff.mpr ⟨p,sep,thin,g⟩
  exact ⟨h.measurements,h.operations,h.inverse_product⟩

#print axioms DirectMeasurements
#print axioms DirectOperations
#print axioms OrbitSource.measurements
#print axioms OrbitSource.operations
#print axioms direct_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
