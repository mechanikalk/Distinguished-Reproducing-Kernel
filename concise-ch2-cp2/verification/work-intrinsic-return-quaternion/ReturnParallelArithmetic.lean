import ContactArithmetic
import ReturnParallelLabDatum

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

open NativeIncidencePlane (Inverse)

/-- Recover the algebra first. On this same chart the one outstanding
comparison is equivalent both to commutation of the skew-adjoint
scalars with one another and to commutation of every scalar pair. -/
theorem pmx_before (h : pmx_base Q e o M) (r : rg_recur Q M)
    (pair : pmv_pair Q P J) (ei : P e i) (je : J j e) (it : Q i t) (jt : ¬ Q j t) :
    ∃ (D N : X → X → Prop) (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop)
      (E I O n r s : Y),
      sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o N ∧
      Bridge (ProbeHit Q D) R F ∧ (∀ a b, SameRow R a b → a=b) ∧ F e E ∧ F o O ∧
      Spine R E I O ∧ Anchor R E ∧ Plus R E I E n O ∧ Times R E I r r n ∧
      Adjoint R E I r s ∧ r ≠ s ∧
      ((∀ A B, pmv_pair Q A B →
        let T := fun x y => ∃ z, B z x ∧ P z y
        ∃ u v t, Chain T A e u ∧ Chain A T e v ∧ Q u t ∧ Q v t) ↔ pmx_datum Q) ∧
      (pmx_datum Q ↔ Abelian R E I) ∧
      (pmx_datum Q ↔ ∀ {x a y b}, Adjoint R E I x a → Plus R E I x a O →
        Adjoint R E I y b → Plus R E I y b O → CommutesAt R E I x y) ∧
      OrbitPlane.AxisLaws R E I O ∧ OrbitPlane.RingLaws R E I O ∧
      (∀ x, Radial R E x → ∃ t, Times R E I t t x) ∧
      (∀ x, Radial R E x → ¬ Origin R x →
        ∃ y, Radial R E y ∧ ¬ Origin R y ∧ Inverse R E I x y ∧ Inverse R E I y x ∧
          ∀ z, Inverse R E I x z ∨ Inverse R E I z x → z=y) ∧
      (∀ x y u, SquareValue R E I x → SquareValue R E I y → ¬ Origin R x →
        Plus R E I x y u → ¬ Origin R u) := by
  have base := (pmx_read h pair ei je it jt).1
  have frame := cpx_marked.mp ⟨base,r⟩
  obtain ⟨D,N,Y,R,F,E,I,O,n,l,s,tau,g,d,sep,de,dz,p,anc,neg,sq,ij,ne,laws⟩ :=
    cpx_setup base r
  have result : pmx_datum Q ↔ rs_test (ProbeHit Q D) := by
    constructor
    · intro ok
      have prod := (rdr_products frame).mp (pmx_exact.mp ok).1
      exact (uc_edges.mp ((uc_before base.1 tau g).mp ((oc_products frame).mp prod))).2
    intro test
    have ov := (uc_before base.1 tau g).mpr (uc_edges.mpr ⟨g,test⟩)
    exact pmx_exact.mpr ⟨(rdr_products frame).mpr ((oc_products frame).mpr ov),
      e,o,M,cpx_read base,r⟩
  exact ⟨D,N,Y,R,F,E,I,O,n,l,s,tau,g,d,sep,de,dz,p,anc,neg,sq,ij,ne,
    (cpx_cycle base r pair ei je it jt).symm.trans pmx_exact.symm,
    result.trans (uc_chart_iff g d de dz sep p anc),
    result.trans (uc_skew_iff g d de dz sep p anc),laws⟩

/-- Recover the scalar laws from the complete relational datum without
passing through a kernel formula, a field model or a time index. -/
theorem pmx_arithmetic (h : pmx_datum Q) :
    ∃ (e o : X) (D : X → X → Prop) (Y : Type) (R : Y → Y → Prop)
      (F : X → Y → Prop) (E I O n r s : Y),
      sc_pair Q D D ∧
      Bridge (ProbeHit Q D) R F ∧ (∀ a b, SameRow R a b → a=b) ∧ F e E ∧ F o O ∧
      Spine R E I O ∧ Plus R E I E n O ∧ Times R E I r r n ∧ Adjoint R E I r s ∧
      r ≠ s ∧ Abelian R E I ∧ AxialPhase R E I O r ∧
      OrbitPlane.AxisLaws R E I O ∧ OrbitPlane.RingLaws R E I O ∧
      (∀ x, Radial R E x → ∃ t, Times R E I t t x) ∧
      (∀ x, Radial R E x → ¬ Origin R x →
        ∃ y, Radial R E y ∧ ¬ Origin R y ∧ Inverse R E I x y ∧ Inverse R E I y x ∧
          ∀ z, Inverse R E I x z ∨ Inverse R E I z x → z=y) ∧
      (∀ x y u, SquareValue R E I x → SquareValue R E I y → ¬ Origin R x →
        Plus R E I x y u → ¬ Origin R u) :=
  cpx_arithmetic (pmx_contact_iff.mp h)

#print axioms pmx_before
#print axioms pmx_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
