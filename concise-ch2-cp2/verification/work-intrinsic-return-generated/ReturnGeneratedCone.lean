import ReturnGeneratedBase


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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}


open Concise.FieldModel
variable {G H : Type} [Base G] [Base H]
variable {P : G → X → Prop} {a₁ a₂ a₃ : G}
/-- A map preserving the field operations reflects zero. -/
theorem ge_null (s : Start Q e f o) (m : ge_map Q e f o P) (i : P a₁ o) :
    a₁ = Base.zero := by
  by_cases h : a₁ = Base.zero
  · exact h
  obtain ⟨y,j⟩ := m.1 (Base.inv a₁)
  have k := ge_times m i j (by rw [Base.mulI h]; exact ge_one m)
  have p := s.1.spine
  have eq := p.incidence.rays.single k (p.times_zero_left (ge_fixed m j).1)
  exact (p.unit (eq.symm ▸ p.origin)).elim

theorem ge_inj (s : Start Q e f o) (m : ge_map Q e f o P) (i : P a₁ x) (j : P a₂ x) :
    a₁ = a₂ := by
  obtain ⟨y,l⟩ := m.1 (-a₂)
  obtain ⟨z,k⟩ := m.1 (a₁ + -a₂)
  have p := s.1.spine
  have eq := p.incidence.single p.moves (ge_plus m i l k) (ge_neg m j l)
  exact Quadratic.sub_zero (ge_null s m (eq ▸ k))

/-- Pull the nonnegative cone back to the stage. -/
def ge_cone (Q : X → X → Prop) (e f : X) (P : G → X → Prop) (a : G) :=
  ∃ x, P a x ∧ SquareValue Q e f x

theorem ge_add_pos (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P a₂) :
    ge_cone Q e f P (a₁+a₂) := by
  obtain ⟨x,ix,sx⟩ := i
  obtain ⟨y,iy,sy⟩ := j
  obtain ⟨z,iz⟩ := m.1 (a₁+a₂)
  exact ⟨z,iz,square_sum s.1.spine s.from_contact sx sy (ge_plus m ix iy iz)⟩

theorem ge_mul_pos (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P a₂) :
    ge_cone Q e f P (a₁*a₂) := by
  obtain ⟨x,ix,sx⟩ := i
  obtain ⟨y,iy,sy⟩ := j
  obtain ⟨z,iz⟩ := m.1 (a₁*a₂)
  exact ⟨z,iz,square_product s.1.spine (unit_central (cx_ab s)) sx sy (ge_times m ix iy iz)⟩

theorem ge_cancel_pos (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P a₂) (eq : a₁+a₂ = Base.zero) :
    a₁ = Base.zero := by
  obtain ⟨x,ix,sx⟩ := i
  obtain ⟨y,iy,sy⟩ := j
  have k := ge_plus m ix iy (eq.symm ▸ ge_zero m : P (a₁+a₂) o)
  exact ge_null s m ((positive_cancel s.1.spine sx sy k).1 ▸ ix)

theorem ge_sign (h : rf_law Q e o) (s : Start Q e f o) (m : ge_map Q e f o P)
    (a : G) : ge_cone Q e f P a ∨ ge_cone Q e f P (-a) := by
  obtain ⟨x,i⟩ := m.1 a
  rcases cb_sign h s (ge_fixed m i) with t|⟨z,k,t⟩
  · exact .inl ⟨x,i,t⟩
  obtain ⟨y,j⟩ := m.1 (-a)
  have p := s.1.spine
  have eq := (Seed.moves p.incidence p.moves).cancel p.origin (ge_neg m i j) k
  exact .inr ⟨z,eq ▸ j,t⟩

theorem ge_dominates (h : rf_law Q e o) (s : Start Q e f o) (m : ge_map Q e f o P)
    (i : ge_cone Q e f P a₁) (j : ge_cone Q e f P (a₁*a₁ + -(a₂*a₂))) :
    ge_cone Q e f P (a₁+a₂) := by
  rcases ge_sign h s m (a₁+a₂) with t|t
  · exact t
  have sub : ge_cone Q e f P (a₁ + -a₂) := by
    rw [show a₁ + -a₂ = (a₁+a₁) + -(a₁+a₂) by bring_nf]
    exact ge_add_pos s m (ge_add_pos s m i i) t
  have zero := ge_cancel_pos s m j (ge_mul_pos s m sub t) (by bring_nf)
  rcases Quadratic.same_square (Quadratic.sub_zero zero) with same|opp
  · rw [← same]
    exact ge_add_pos s m i i
  rw [opp,Base.neg_add]
  have p := s.1.spine
  exact ⟨_,ge_zero m,o,o,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩

theorem ge_positive_iff (s : Start Q e f o) (t : Concise.FieldModel.Ordered.Total G)
    (m : ge_ordered Q e f o P) (i : P a₁ x) :
    Base.pos a₁ ↔ SquareValue Q e f x := by
  refine ⟨m.2 i,?_⟩
  intro pos
  rcases t.total a₁ with p|p
  · exact p
  obtain ⟨y,iy⟩ := m.1.1 (-a₁)
  have z := (positive_cancel s.1.spine pos (m.2 iy p) (ge_neg m.1 i iy)).1
  rw [ge_null s m.1 (z ▸ i : P a₁ o)]
  exact Concise.FieldModel.Ordered.nn_zero

#print axioms ge_null
#print axioms ge_inj
#print axioms ge_cone
#print axioms ge_add_pos
#print axioms ge_mul_pos
#print axioms ge_cancel_pos
#print axioms ge_sign
#print axioms ge_dominates
#print axioms ge_positive_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
