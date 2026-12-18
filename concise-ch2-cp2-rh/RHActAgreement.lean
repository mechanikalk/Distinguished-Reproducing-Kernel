import RHActRecover
import RHActTwo

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


variable {F G : X → X → X → X → Prop}

/-- The observed response in one cell preserves every live reading.
    The graph contains all names of each returned row. -/
theorem act_regular (w : rw_marked Q e o f M D P)
    (source : ∀ x y, ∃ a, Aligned Q e a ∧ ∀ p z, F x y p z ↔ am_mul Q e o a p z) :
    ∀ x y, (∀ p, ∃ z, F x y p z) ∧
    (∀ p u v, F x y p u → Contact.Row Q u v → F x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → F x y p u → F x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v := by
  intro x y
  obtain ⟨a,ax,read⟩ := source x y
  refine ⟨?_,?_,?_⟩
  · intro p
    obtain ⟨z,m,_⟩ := am_total w ax p
    exact ⟨z,(read p z).mpr m⟩
  · intro p u v pu uv
    exact (read p v).mpr (am_move w ((read p u).mp pu) am_refl am_refl uv)
  intro k p q u v live pu qv pq
  exact (frame_directional w.1).mpr (ad_compare w live ((read p u).mp pu)
    ((read q v).mp qv) ((frame_directional w.1).mp pq))

theorem act_agreement (s : rax_solution Q e K L) :
    (∀ x y, (∀ p, ∃ z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z) ∧
    (∀ p u v, CellAction Q (CalFirst (Contact.Agree Q)) x y p u → Contact.Row Q u v → CellAction Q (CalFirst (Contact.Agree Q)) x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → CellAction Q (CalFirst (Contact.Agree Q)) x y p u → CellAction Q (CalFirst (Contact.Agree Q)) x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v) ∧
    (∀ x y, (∀ p, ∃ z, CellAction Q (CalSecond (Contact.Agree Q)) x y p z) ∧
    (∀ p u v, CellAction Q (CalSecond (Contact.Agree Q)) x y p u → Contact.Row Q u v → CellAction Q (CalSecond (Contact.Agree Q)) x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → CellAction Q (CalSecond (Contact.Agree Q)) x y p u → CellAction Q (CalSecond (Contact.Agree Q)) x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  have cell := act_cell s (ra_origin w)
  constructor
  · apply act_regular w
    intro x y
    obtain ⟨a,ha,_⟩ := (ac_total w x y).1
    have ka := (k _ _ _).mpr ha
    exact ⟨a,(compact_entries w k).1 _ _ _ ka,fun p z =>
      (cell x y p z).1.trans (act_apply w (compact_entries w k).2.1 ka)⟩
  apply act_regular w
  intro x y
  obtain ⟨b,hb,_⟩ := (ac_total w x y).2
  have lb := (l _ _ _).mpr hb
  exact ⟨b,(partner_entries w l).1 _ _ _ lb,fun p z =>
    (cell x y p z).2.trans (act_apply w (partner_entries w l).2.1 lb)⟩

/-- A proof of equality for the full response, including all aliases.
    Agreement at two columns suffices. -/
theorem act_columns (w : rw_marked Q e o f M D P)
    (fa : ∀ x y, (∀ p, ∃ z, F x y p z) ∧
    (∀ p u v, F x y p u → Contact.Row Q u v → F x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → F x y p u → F x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v)
    (ga : ∀ x y, (∀ p, ∃ z, G x y p z) ∧
    (∀ p u v, G x y p u → Contact.Row Q u v → G x y p v) ∧
    ∀ k p q u v, ¬ Origin Q k → G x y p u → G x y q v →
      Contact.Agree Q k p q → Contact.Agree Q k u v)
    (diff : ¬ Contact.Row Q i j)
    (one : ∀ x y z, F x y i z ↔ G x y i z) (two : ∀ x y z, F x y j z ↔ G x y j z) :
    ∀ x y p z, F x y p z ↔ G x y p z := by
  intro x y p z
  obtain ⟨ft,fr,fp⟩ := fa x y
  obtain ⟨gt,gr,gp⟩ := ga x y
  obtain ⟨a,ia⟩ := ft i
  obtain ⟨b,jb⟩ := ft j
  have same {u v : X} (pu : F x y p u) (pv : G x y p v) :=
    act_two_values (A:=F x y) (B:=G x y) w
      ⟨ft,fun {_ _ _ _ _} => fp _ _ _ _ _⟩ ⟨gt,fun {_ _ _ _ _} => gp _ _ _ _ _⟩
      diff ia ((one x y a).mp ia) jb ((two x y b).mp jb) pu pv
  constructor
  · intro fz
    obtain ⟨v,pv⟩ := gt p
    exact gr p v z pv (am_rev (same fz pv))
  intro gz
  obtain ⟨u,pu⟩ := ft p
  exact fr p u z pu (same pu gz)

#print axioms act_regular
#print axioms act_agreement
#print axioms act_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
