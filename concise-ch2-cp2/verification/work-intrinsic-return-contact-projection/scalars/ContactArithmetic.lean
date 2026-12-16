import ReturnContactDatum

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

/-- Arithmetic before the cyclic comparison. The root of minus one is
already different from its adjoint. No scalar commutativity is required. -/
theorem cpx_setup (h : cpx_base Q e o M) (recur : rg_recur Q M) :
    ∃ (D N : X → X → Prop) (Y : Type) (R : Y → Y → Prop) (F : X → Y → Prop)
      (E I O n r s : Y),
      sc_pair Q D D ∧ uc_base (ProbeHit Q D) e o N ∧
      Bridge (ProbeHit Q D) R F ∧ (∀ a b, SameRow R a b → a=b) ∧ F e E ∧ F o O ∧
      Spine R E I O ∧ Anchor R E ∧ Plus R E I E n O ∧ Times R E I r r n ∧
      Adjoint R E I r s ∧ r ≠ s ∧
      OrbitPlane.AxisLaws R E I O ∧ OrbitPlane.RingLaws R E I O ∧
      (∀ x, Radial R E x → ∃ t, Times R E I t t x) ∧
      (∀ x, Radial R E x → ¬ Origin R x →
        ∃ y, Radial R E y ∧ ¬ Origin R y ∧ Inverse R E I x y ∧ Inverse R E I y x ∧
          ∀ z, Inverse R E I x z ∨ Inverse R E I z x → z=y) ∧
      (∀ x y u, SquareValue R E I x → SquareValue R E I y → ¬ Origin R x →
        Plus R E I x y u → ¬ Origin R u) := by
  have frame := cpx_marked.mp ⟨h,recur⟩
  obtain ⟨sym,D,N,t,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨n,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial R E E from .inl rfl) (zero_axis p.origin)
  obtain ⟨r,sq⟩ := uc_roots g d de dz sep p
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨s,ij⟩ := adjoint_exists p (product_axes sq).1
  have ne := phl_nonreal p neg sq ij
  exact ⟨D,N,Y,R,F,E,I,O,n,r,s,t,g,d,sep,de,dz,p,anc,neg,sq,ij,ne,
    p.arithmetic,p.ring,fun _ => uc_roots g d de dz sep p,
    fun _ => p.two_sided_inverse,fun _ _ _ => norm_sum_live p⟩

/-- Recover the scalar laws from the complete relational datum without
passing through a kernel formula, a field model or a time index. -/
theorem cpx_arithmetic (h : cpx_datum Q) :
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
        Plus R E I x y u → ¬ Origin R u) := by
  have test := (cpx_exact.mp h).1
  obtain ⟨e,o,M,base,recur,_⟩ := h
  obtain ⟨D,N,Y,R,F,E,I,O,n,r,s,t,g,d,sep,de,dz,p,anc,neg,sq,ij,ne,laws⟩ :=
    cpx_setup base recur
  have frame := cpx_marked.mp ⟨base,recur⟩
  have proc := (uc_before base.1 t g).mp
    ((oc_products frame).mp ((rdr_products frame).mp test))
  have ab : Abelian R E I := uc_scalar proc d de dz sep p anc
  exact ⟨e,o,D,Y,R,F,E,I,O,n,r,s,t,d,sep,de,dz,p,neg,sq,ij,ne,ab,
    sy_skew p ab neg sq,laws⟩

#print axioms cpx_setup
#print axioms cpx_arithmetic
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
