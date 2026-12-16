import ReturnEntryPlus
import ReturnEntryPairing
import ReturnEntryPolarity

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
theorem ent_origin (fr : ent_frame Q e o M) :
    ∃ D N, ((D=Eq ∧ N=M) ∨ (Q e e ∧ D=po_neg Q o ∧ N=Chain (po_neg Q o) M)) ∧
      sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o N := by
  have cf := oc_forward (cpx_marked.mp (ent_marked.mp fr))
  rcases cf_cases cf with b|⟨ee,b⟩
  · exact ⟨Eq,M,.inl ⟨rfl,rfl⟩,sc_refl Q,cf_move_base (fun x y => (identity_probe x y).symm) b⟩
  exact ⟨_,_,.inr ⟨ee,rfl,rfl⟩,(cf_opposite (cf_unmarked cf).2.2.2).1,b⟩

/-- Reconstruct the normalized table, projective pairing and both
operations with no externally supplied plane or scalar operations. -/
theorem ent_arithmetic (ok : ent_datum Q) :
    ∃ e o M D N, ent_frame Q e o M ∧
      ((D=Eq ∧ N=M) ∨ (Q e e ∧ D=po_neg Q o ∧ N=Chain (po_neg Q o) M)) ∧
      (∀ x y, ∃ t, ent_kernel Q e x y t ∧ ∀ z, ent_kernel Q e x y z → z=t) ∧
      (∃ k, Radial Q e k ∧ ∀ x y, Q x y ↔ ent_kernel Q e x y k) ∧
      (∀ x y t, ent_kernel Q e x y t ↔ Projective.pairing (ProbeHit Q D) e y x t) ∧
      ∃ (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop) (E I O : Y),
        Bridge (ProbeHit Q D) R F ∧ F e E ∧ F o O ∧ Spine R E I O ∧ Anchor R E ∧
        ∀ a b z a' b' z', Radial Q e a → Radial Q e b → Radial Q e z →
          F a a' → F b b' → F z z' →
          (ent_mul (ent_kernel Q e) e a b z ↔ Times R E I a' b' z') ∧
          (ent_add (ent_kernel Q e) e o N a b z ↔ Plus R E I a' b' z') := by
  have keep := ok
  obtain ⟨e,o,M,fr,_⟩ := keep
  obtain ⟨D,N,side,s,g⟩ := ent_origin fr
  have h := (ent_marked.mp fr).1
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  refine ⟨e,o,M,D,N,fr,side,(ent_normal h).1,(ent_normal h).2.2.1,
    fun _ _ _ => (ent_twist_kernel h s g).symm.trans (ent_pairing g),
    Y,R,F,E,I,O,d,de,dz,p,anc,?_⟩
  intro a b z a' b' z' ra rb rz da db df
  exact ⟨ent_times h ok s g d de dz p sep ra rb rz da db df,
    ent_plus h ok s g d de dz p sep ra rb rz da db df⟩

#print axioms ent_origin
#print axioms ent_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
