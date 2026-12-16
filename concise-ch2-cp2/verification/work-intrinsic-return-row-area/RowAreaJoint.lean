import RowAreaChoice
import RowAreaReturn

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

/-- A single nonzero collapse on a compact contact is equivalent, in
    the joint test, to requiring return at the marked point. -/
theorem rax_contact (w : rw_marked Q e o f M D P) :
    rax_admits Q e R₀ ↔ rpb_law Q e o R₀ :=
  (rax_admission w).trans (rpb_iff w).symm

/-- The identity change passes the other tests. It fails the cycle
    test precisely because it never collapses a nonblank row. -/
theorem rax_identity (w : rw_marked Q e o f M D P) :
    rpb_test Q o (fun _ _ v u => SameRow Q v u) ∧
    ¬ rax_admits Q e (fun _ _ v u => SameRow Q v u) := by
  constructor
  · refine ⟨fun _ _ v => ⟨v,am_refl⟩,?_,fun s => am_rev s,?_⟩
    · intro k x a y v u b _ s t _ i _
      exact (s i).symm.trans (t i)
    intro x y v k u t s j
    exact (s k).symm.trans (rw_column w.1 j)
  intro adm
  obtain ⟨_,_,_,v,u,_,nv,vu,ou⟩ := (rax_contact w).mp adm
  exact nv (fun i h => ou i ((vu i).mp h))

/-- Exact reproduction at a supplied exponent is strictly weaker.
    Both links and all regenerated values can agree with that input
    while the stationary observation test rejects its two tables. -/
theorem rax_counter (w : rw_marked Q e o f M D P) :
    Equivalent (Links (rgc_eval Q e o e)) (Links (ac_compact Q e o)) ∧
    Equivalent (Links (rgc_partner Q e o e)) (Links (ac_partner Q e o)) ∧
    (∃ N, ((Q e e ∧ N = Links (rgc_partner Q e o e)) ∨
        (¬ Q e e ∧ N = Links (rgc_eval Q e o e))) ∧
      Equivalent Q N ∧ rw_marked N e o f M D P ∧
      ∀ x y z, (rgc_eval Q e o e x y z ↔ rgc_eval N e o e x y z) ∧
        (rgc_partner Q e o e x y z ↔ rgc_partner N e o e x y z)) ∧
    ¬ rax_observe Q e (rgc_eval Q e o e) (rgc_partner Q e o e) := by
  obtain ⟨c,p,b,_,h,no⟩ := rgc_linear w
  obtain ⟨N,face,d,t,_,_,g⟩ := rret_replay w (rc_one w) (am_one_live w)
  exact ⟨c,p,⟨N,face,d,t,g⟩,fun o => no b (((rax_formula w).mp o).1 e e b |>.mp h) am_refl⟩

/-- The same witnesses give the formula-free observation, both formulas,
    exact decoding, strictness of the cycle test and the two independent
    powers test. No response or exponent is supplied as a hypothesis. -/
theorem rax_joint (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P K L, rw_marked Q e o f M D P ∧
      rax_solution Q e K L ∧ rax_observe Q e K L ∧
      (∀ A, rax_admits Q e A ↔ rpb_law Q e o A) ∧
      (∀ U V, rax_observe Q e U V ↔
        (∀ x y z, U x y z ↔ ac_compact Q e o x y z) ∧
        (∀ x y z, V x y z ↔ ac_partner Q e o x y z)) ∧
      (∀ i j, rax_observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        rd_height Q e o i ∧ rd_height Q e o j) ∧
      ¬ rax_observe Q e (rgc_eval Q e o e) (rgc_partner Q e o e) := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  obtain ⟨K,L,s⟩ := rax_exists w
  refine ⟨e,o,f,M,D,P,K,L,w,rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,s⟩,s,
    fun _ => rax_contact w,fun _ _ => rax_formula w,?_,(rax_counter w).2.2.2⟩
  intro i j
  exact (rax_degree w).trans ⟨fun p => ⟨(rd_equiv w).mp p.1,(rd_equiv w).mp p.2⟩,
    fun p => ⟨(rd_equiv w).mpr p.1,(rd_equiv w).mpr p.2⟩⟩

#print axioms rax_contact
#print axioms rax_identity
#print axioms rax_counter
#print axioms rax_joint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
