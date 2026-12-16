import RowAreaObserve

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

variable {p q r s n g : X}

variable {R₀ : X → X → X → X → Prop}

variable {R₁ : X → X → X → X → Prop}

/-- A stationary comparison is unchanged if a different name of the
    moved point is produced. This argument uses no area formula. -/
theorem rax_relabel (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁) (uv : SameRow Q u v)
    (h : rf_reproduce Q (R₀ x y) u z) : rf_reproduce Q (R₁ x y) v z := by
  intro k i j vi kj
  obtain ⟨a,ua⟩ := r.1 x y u
  obtain ⟨b,kb⟩ := r.1 x y k
  have ai := rmv_unique w (rmv_change w (r.2 ua) am_refl am_refl uv am_refl) (s.2 vi)
  have bj := rmv_unique w (r.2 kb) (s.2 kj)
  intro B test t
  have p := (h ua kb) B test t
  have p' := test.1 a b i (fun _ _ g _ => ai g) p
  exact test.2.1 i b j (fun _ _ g _ => bj g) p'

theorem rax_action (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁)
    (h : rf_action Q R₀ x y v z) : rf_action Q R₁ x y v z := by
  obtain ⟨u,vu,back⟩ := h
  obtain ⟨t,vt⟩ := s.1 x y v
  exact ⟨t,vt,rax_relabel w r s (rmv_unique w (r.2 vu) (s.2 vt)) back⟩

theorem rax_read (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁)
    (h : rf_reproduce Q (rf_action Q R₀ x y) a b) :
    rf_reproduce Q (rf_action Q R₁ x y) a b :=
  fun i j => h (rax_action w s r i) (rax_action w s r j)

theorem rax_dual (w : rw_marked Q e o f M D P)
    (r : raq_move Q e o R₀) (s : raq_move Q e o R₁)
    (h : rf_partner Q R₀ e x y z) : rf_partner Q R₁ e x y z := by
  obtain ⟨t,c,i⟩ := h
  refine ⟨t,(raq_cycle w s).mpr ((raq_cycle w r).mp c),?_⟩
  rcases i with ⟨o,g⟩|g
  · exact .inl ⟨o,fun a b => rax_read w r s g a b⟩
  exact .inr (fun a b => rax_read w r s g a b)

/-- Uniqueness by transport of probes, independently of computing any
    determinant or evaluating a power. -/
theorem rax_rigid (w : rw_marked Q e o f M D P)
    {U₀ V₀ : X → X → X → Prop} (p : rax_observe Q e K L) (t : rax_observe Q e U₀ V₀) :
    (∀ x y z, K x y z ↔ U₀ x y z) ∧ (∀ x y z, L x y z ↔ V₀ x y z) := by
  obtain ⟨_,l,h,k⟩ := p
  obtain ⟨_,m,i,j⟩ := t
  have r := (rax_admission w).mp l
  have s := (rax_admission w).mp m
  exact ⟨fun x y z => (h x y z).trans (Iff.trans
      ⟨fun a {_ _ _} b c => rax_read w r s a b c,fun a {_ _ _} b c => rax_read w s r a b c⟩ (i x y z).symm),
    fun x y z => (k x y z).trans (Iff.trans ⟨rax_dual w r s,rax_dual w s r⟩ (j x y z).symm)⟩

/-- This statement and its proof do not require the area or power
    calculations. Totality of the output cells is checked separately. -/
theorem rax_rigidity (h : Concise.ContactInput.rows Q) :
    ∃ e K L, rax_observe Q e K L ∧
      (∀ U V, rax_observe Q e U V →
        (∀ x y z, K x y z ↔ U x y z) ∧ (∀ x y z, L x y z ↔ V x y z)) ∧
      (∀ A B, rax_admits Q e A → rax_admits Q e B →
        ∀ x y v u z, A x y v u → B x y v z → SameRow Q u z) ∧
      ∀ A, rax_admits Q e A → ∃ n z, rf_cycle Q A e n ∧ A n e e z ∧ Origin Q z := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨K,L,p⟩ := rax_exists w
  refine ⟨e,K,L,p,fun _ _ => rax_rigid w p,
    fun _ _ a b _ _ _ _ _ m k => rax_unique w a b m k,?_⟩
  intro A a
  have law := a o (ra_origin w)
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨z,hz⟩ := law.1.1 n e e
  have cyc := rax_cycle w law.1 en
  exact ⟨n,z,cyc,hz,law.2 n z cyc hz⟩

#print axioms rax_relabel
#print axioms rax_action
#print axioms rax_read
#print axioms rax_dual
#print axioms rax_rigid
#print axioms rax_rigidity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
