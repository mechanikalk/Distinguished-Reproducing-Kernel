import ReturnLimitTable
import ReturnLimitBinary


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- Ask only for reproduction of profiles whose complete answer at
    every individual probe has already been decided. -/
def lim_checked (Q : X → X → Prop) (e o : X) :=
  ∀ S : Nat → X → Prop,
    (∀ n z, S n z → ∃ x, Projective.quadrance Q e true o x z) →
    (∀ n, ∃ z, S n z ∧ ∀ w, S n w → NormTest Q e w z) →
    (∀ n z, S n z → S (n+1) z) →
    (∀ n, ∃ z, S (n+1) z ∧ ∀ w, S n w → ¬ NormTest Q e z w) →
    (∀ b, lub_cap Q e o b → (∀ n z, S n z → NormTest Q e z b) ∨
      ¬ (∀ n z, S n z → NormTest Q e z b)) →
    ∃ a, lub_cap Q e o a ∧ ∀ b, lub_cap Q e o b →
      (NormTest Q e a b ↔ ∀ n z, S n z → NormTest Q e z b)

def lim_ready (K : X → X → X → Prop) (e : X) :=
  ∃ o, Origin (Links K) o ∧ lim_checked (Links K) e o

theorem lim_or_all (w : lim_wlpo) (P : Nat → Prop) (dec : ∀ n, P n ∨ ¬ P n) :
    (∀ n, P n) ∨ ¬ (∀ n, P n) := by
  have d : ∀ n, (¬ P n) ∨ ¬ ¬ P n := by
    intro n
    exact (dec n).elim (fun a => .inr (fun no => no a)) Or.inl
  rcases w _ d with yes|no
  · exact .inl fun n => (dec n).resolve_right (yes n)
  exact .inr fun ok => no (fun n bad => bad (ok n))

theorem lim_decide (h : rf_solution Q e K L) (z : Origin (Links K) o)
    (a : lub_cap (Links K) e o x) (b : lub_cap (Links K) e o y) :
    NormTest (Links K) e x y ∨ ¬ NormTest (Links K) e x y := by
  obtain ⟨Y,R,E,F,O,u⟩ := cx_source h
  obtain ⟨law,s,T,d,g⟩ := u
  obtain ⟨v,i⟩ := d.left o
  obtain ⟨X₁,j⟩ := d.left x
  obtain ⟨X₂,k⟩ := d.left y
  have ax : DistinctAxis (Links K) e := (rf_again h).1.1
  have zo : T o O := s.1.spine.pin ((d.origin i).mp z) ▸ i
  have fx := ((lub_cap_iff law s).mp ((lub_bridge_cap ax s.1.axis d g zo j).mp a)).1
  have fy := ((lub_cap_iff law s).mp ((lub_bridge_cap ax s.1.axis d g zo k).mp b)).1
  have eq := (lub_bridge_norm ax s.1.axis d g j k).trans (norm_test s.1.spine s.from_contact _ _)
  exact (lub_decide_le law s fx fy).elim (fun t => .inl (eq.mpr t)) (fun t => .inr (fun p => t (eq.mp p)))

theorem lim_trans (h : rf_solution Q e K L) (xy : NormTest (Links K) e x y)
    (yz : NormTest (Links K) e y z) : NormTest (Links K) e x z := by
  obtain ⟨_,_,_,_,_,_,s,T,d,g⟩ := cx_source h
  have ax : DistinctAxis (Links K) e := (rf_again h).1.1
  obtain ⟨_,i⟩ := d.left x
  obtain ⟨_,j⟩ := d.left y
  obtain ⟨_,k⟩ := d.left z
  have test := norm_test s.1.spine s.from_contact
  exact (lub_bridge_norm ax s.1.axis d g i k).mpr ((test _ _).mpr
    (norm_trans s.1.spine s.from_contact
      ((test _ _).mp ((lub_bridge_norm ax s.1.axis d g i j).mp xy))
      ((test _ _).mp ((lub_bridge_norm ax s.1.axis d g j k).mp yz))))

/-- Separate deciding all upper tests from representing those answers
    by one value. The choice of origin is internal to the table. -/
theorem lim_split (h : rf_solution Q e K L) :
    lim_table K e ↔ lim_ready K e ∧ lim_wlpo := by
  constructor
  · intro c
    obtain ⟨_,_,_,_,_,u⟩ := cx_source h
    have w := lim_strict_logic u.1 u.2.1 ((lim_frame h u).mp c)
    obtain ⟨o,z,p⟩ := c
    exact ⟨⟨o,z,fun S a b d g _ => p S a b d g⟩,w⟩
  rintro ⟨⟨o,z,p⟩,w⟩
  refine ⟨o,z,?_⟩
  intro S read top keep grow
  refine p S read top keep grow ?_
  intro b cb
  apply lim_or_all w
  intro n
  obtain ⟨x,hx,ub⟩ := top n
  rcases lim_decide h z (.inl (read n x hx)) cb with yes|no
  · exact .inl (fun v hv => lim_trans h (ub v hv) yes)
  exact .inr (fun all => no (all x hx))

theorem lim_full_split (h : rf_solution Q e K L) :
    lub_table K e ↔ lim_ready K e ∧ (∀ P : Prop, ¬ P ∨ ¬ ¬ P) := by
  apply (lub_logic_split h).trans
  constructor
  · rintro ⟨t,w⟩
    exact ⟨((lim_split h).mp ((lim_table_iff h).mpr t)).1,w⟩
  rintro ⟨r,w⟩
  have p : lim_wlpo := by
    intro P _
    rcases w (∃ n, P n) with no|yes
    · exact .inl (fun i pi => no ⟨i,pi⟩)
    exact .inr (fun none => yes (fun ⟨i,pi⟩ => none i pi))
  exact ⟨(lim_table_iff h).mp ((lim_split h).mpr ⟨r,p⟩),w⟩

#print axioms lim_checked
#print axioms lim_ready
#print axioms lim_or_all
#print axioms lim_decide
#print axioms lim_trans
#print axioms lim_split
#print axioms lim_full_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
