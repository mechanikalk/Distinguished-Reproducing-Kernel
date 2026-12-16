import RowAreaObserve
import RowAreaDegree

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

/-- The two exponents can vary independently. One stationary test on
    each face is sufficient. The opposite point is found by a cycle. -/
theorem rax_samples (w : rw_marked Q e o f M D P) (r : rax_admits Q e R₀)
    (cyc : rf_cycle Q R₀ e n) (p : rf_value Q R₀ e e e u) (t : rf_partner Q R₀ e n e v) :
    (rgc_eval Q e o a e e u ↔ rd_terminal Q e o a) ∧
    (rgc_partner Q e o b n e v ↔ rd_terminal Q e o b) := by
  have s := (rax_admission w).mp r
  exact ⟨raq_forward_count w s p,raq_reverse_count w s ((raq_cycle w s).mp cyc) t⟩

theorem rax_degree (w : rw_marked Q e o f M D P) :
    rax_observe Q e (rgc_eval Q e o a) (rgc_partner Q e o b) ↔
      rd_terminal Q e o a ∧ rd_terminal Q e o b := by
  obtain ⟨i,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨j,ej⟩ := (an_group w).reversible.total i e
  constructor
  · rintro ⟨R,r,k,l⟩
    have s := (rax_admission w).mp r
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨u,h,_⟩ := (ac_total w e e).1
    obtain ⟨v,g,_⟩ := (ac_total w n e).2
    have p : rf_value Q R e e e u := fun h₁ h₂ => (raq_compact w s).mpr h h₁ h₂
    have t := (raq_partner w s).mpr g
    exact ⟨(raq_forward_count w s p).mp ((k _ _ _).mpr p),
      (raq_reverse_count w s en t).mp ((l _ _ _).mpr t)⟩
  rintro ⟨ta,tb⟩
  have ia := (ag_rows w am_refl am_refl ((rd_terminal_iff w ee ej).mp ta)).mpr ej
  have ib := (ag_rows w am_refl am_refl ((rd_terminal_iff w ee ej).mp tb)).mpr ej
  exact (rax_formula w).mpr ⟨fun _ _ _ => (rgc_third w ee ia).1,fun _ _ _ => (rgc_third w ee ib).2⟩

theorem rax_selection (h : Concise.ContactInput.rows Q) :
    ∃ e o f M D P R₀ n u v b c, rw_marked Q e o f M D P ∧
      rax_admits Q e R₀ ∧ rf_cycle Q R₀ e n ∧
      rf_value Q R₀ e e e u ∧ rf_partner Q R₀ e n e v ∧
      IntrinsicSum Q e e b ∧ IntrinsicSum Q b e c ∧ rd_terminal Q e o c ∧
      (∀ i, rd_terminal Q e o i ↔ SameRow Q i c) ∧
      (∀ i, rd_terminal Q e o i ↔ rd_height Q e o i) ∧
      (∀ i j, rax_observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        rd_terminal Q e o i ∧ rd_terminal Q e o j) ∧
      ∀ i j, rax_observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        rgc_eval Q e o i e e u ∧ rgc_partner Q e o j n e v := by
  obtain ⟨e,o,f,M,D,P,w⟩ := rw_literal.mp h
  have s := raq_canonical w
  have r := (rax_admission w).mpr s
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨u,p,_⟩ := (ac_total w e e).1
  obtain ⟨v,t,_⟩ := (ac_total w n e).2
  obtain ⟨b,ee⟩ := (an_group w).reversible.total e e
  obtain ⟨c,be⟩ := (an_group w).reversible.total b e
  have pp : rf_value Q (rmv Q e o) e e e u := fun h₁ h₂ => (raq_compact w s).mpr p h₁ h₂
  have tt := (raq_partner w s).mpr t
  have cyc := (raq_cycle w s).mpr en
  refine ⟨e,o,f,M,D,P,_,n,u,v,b,c,w,r,cyc,pp,tt,ee,be,(rd_terminal_iff w ee be).mpr am_refl,
    fun _ => rd_terminal_iff w ee be,fun _ => rd_equiv w,fun _ _ => rax_degree w,?_⟩
  intro i j
  obtain ⟨g,k⟩ := rax_samples (a := i) (b := j) w r cyc pp tt
  exact (rax_degree w).trans ⟨fun z => ⟨g.mpr z.1,k.mpr z.2⟩,fun z => ⟨g.mp z.1,k.mp z.2⟩⟩

#print axioms rax_samples
#print axioms rax_degree
#print axioms rax_selection
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
