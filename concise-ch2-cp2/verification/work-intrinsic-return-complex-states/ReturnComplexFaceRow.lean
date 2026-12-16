import ReturnComplexFaceColumn


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}

/-- Negating both inputs preserves each reading separately. -/
theorem cs_face_preserves (g : gr_return Q e o M)
    (xa : po_neg Q o x a) (yb : po_neg Q o y b) (sign : Bool) (z : X) :
    Dual Q e sign x y z ↔ Dual Q e sign a b z := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,dz,st,_⟩ := ir_iff.mp (ex_reconstruct (gr_exact.mp g))
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  obtain ⟨u,dx⟩ := d.left x
  obtain ⟨v,dy⟩ := d.left y
  obtain ⟨c,da⟩ := d.left a
  obtain ⟨k,db⟩ := d.left b
  obtain ⟨w,dw⟩ := d.left z
  have n := (ir_carry_sum d dx da dz).mp xa
  have t := (ir_carry_sum d dy db dz).mp yb
  have carry := ir_carry_dual p s d de
  refine (carry sign dx dy dw).trans (Iff.trans ?_ (carry sign da db dw).symm)
  exact exists_congr fun _ => and_congr (exists_congr fun _ =>
    and_congr (negate_pairing st.1.spine n t _) Iff.rfl) Iff.rfl

theorem cs_face_simultaneous (h : rf_solution Q e K L)
    (xa : cs_face_neg Q x a) (yb : cs_face_neg Q y b) (z : X) :
    (K x y z ↔ K a b z) ∧ (L x y z ↔ L a b z) := by
  obtain ⟨q,_,_,g,r⟩ := po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨k,l⟩ := (uf_test g).mp r
  have neg := (cs_face_core (e:=e) q).1
  have n := (cs_face_at g.1).mp ((neg x a).mpr xa)
  have m := (cs_face_at g.1).mp ((neg y b).mpr yb)
  exact ⟨(k x y z).trans ((cs_face_preserves g n m true z).trans (k a b z).symm),
    (l x y z).trans ((cs_face_preserves g n m false z).trans (l a b z).symm)⟩

/-- A row reversal has exactly the effect of a column reversal. -/
theorem cs_face_row (h : rf_solution Q e K L) (xa : cs_face_neg Q x a) (y z : X) :
    (L x y z ↔ ∃ d, K a y d ∧ FlipLabel Q e d z) ∧
    (K x y z ↔ ∃ d, L a y d ∧ FlipLabel Q e d z) := by
  obtain ⟨m,s,_⟩ := cs_face_action (po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))).1
  obtain ⟨b,yb⟩ := m.left y
  obtain ⟨l,k⟩ := cs_face_column h yb x z
  have both := cs_face_simultaneous h xa (s _ _ yb)
  exact ⟨l.trans (exists_congr fun d => and_congr (both d).1 Iff.rfl),
    k.trans (exists_congr fun d => and_congr (both d).2 Iff.rfl)⟩

/-- The transfer is entrywise when the reciprocal labels are given. -/
theorem cs_face_cell (h : rf_solution Q e K L) (yb : cs_face_neg Q y b)
    (az : FlipLabel Q e a z) (x : X) :
    (K x b a ↔ L x y z) ∧ (L x b a ↔ K x y z) := by
  obtain ⟨l,k⟩ := cs_face_column h yb x z
  have unique := (cs_face_inverse h az).2
  refine ⟨Iff.trans ?_ l.symm,Iff.trans ?_ k.symm⟩
  · exact ⟨fun u => ⟨a,u,az⟩,fun ⟨_,v,q⟩ => unique _ q ▸ v⟩
  exact ⟨fun u => ⟨a,u,az⟩,fun ⟨_,v,q⟩ => unique _ q ▸ v⟩

#print axioms cs_face_preserves
#print axioms cs_face_simultaneous
#print axioms cs_face_row
#print axioms cs_face_cell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
