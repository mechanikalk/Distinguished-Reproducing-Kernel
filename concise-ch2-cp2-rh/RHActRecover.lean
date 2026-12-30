import RHActCell
import RHKernelDiagonal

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


/-- Uniqueness of a coefficient up to rows suffices to compute
    the whole response using any one of its names. -/
theorem act_apply (w : rw_marked Q e o f M D P)
    (one : ∀ x y a b, K x y a → K x y b → SameRow Q a b) (ka : K x y a) :
    (∃ c, K x y c ∧ am_mul Q e o c p z) ↔ am_mul Q e o a p z := by
  refine ⟨?_,fun m => ⟨a,ka,m⟩⟩
  rintro ⟨c,kc,m⟩
  exact am_move w m (one x y c a kc ka) am_refl am_refl

/-- The response is total and its outputs form one complete row class. -/
theorem act_total (s : rax_solution Q e K L) :
    ∀ x y p, ∃ a b,
    (∀ z, CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ Contact.Row Q z a) ∧
    (∀ z, CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ Contact.Row Q z b) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨ax,one,_⟩ := compact_entries w k
  obtain ⟨bx,two,_⟩ := partner_entries w l
  intro x y p
  obtain ⟨⟨c,h,_⟩,d,g,_⟩ := ac_total w x y
  have kc := (k x y c).mpr h
  have ld := (l x y d).mpr g
  obtain ⟨a,ca,ca'⟩ := am_total w (ax x y c kc) p
  obtain ⟨b,db,db'⟩ := am_total w (bx x y d ld) p
  have cell := act_cell s (ra_origin w) x y p
  exact ⟨a,b,fun z => (cell z).1.trans ((act_apply w one kc).trans
      ⟨ca' z,fun r => am_move w ca am_refl am_refl (am_rev r)⟩),
    fun z => (cell z).2.trans ((act_apply w two ld).trans
      ⟨db' z,fun r => am_move w db am_refl am_refl (am_rev r)⟩)⟩

/-- Evaluation at the unit recovers both original graphs exactly. -/
theorem act_read (s : rax_solution Q e K L) :
    ∀ x y a, (CellAction Q (CalFirst (Contact.Agree Q)) x y e a ↔ K x y a) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y e a ↔ L x y a) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  intro x y a
  obtain ⟨first,second⟩ := act_cell s (ra_origin w) x y e a
  constructor
  · apply first.trans
    refine ⟨?_,fun ka => ⟨a,ka,am_one_right w ((compact_entries w k).1 x y a ka)⟩⟩
    rintro ⟨c,kc,m⟩
    have ca := am_congr w (am_one_right w (ad_axis w m)) m am_refl am_refl
    exact (k x y a).mpr ((ac_move w am_refl am_refl ca).1 ((k x y c).mp kc))
  apply second.trans
  refine ⟨?_,fun la => ⟨a,la,am_one_right w ((partner_entries w l).1 x y a la)⟩⟩
  rintro ⟨d,ld,m⟩
  have da := am_congr w (am_one_right w (ad_axis w m)) m am_refl am_refl
  exact (l x y a).mpr ((ac_move w am_refl am_refl da).2 ((l x y d).mp ld))

/-- Every possible solution pair is obtained by evaluating the
    two actions on the same admissible input. -/
theorem act_criterion (s : rax_solution Q e K L) (zero : Origin Q o) :
    rax_solution Q i U V ↔ (Q i i ∨ ∃ n, IntrinsicSum Q i n o ∧ Q n i) ∧
    (∀ x y a, U x y a ↔ CellAction Q (CalFirst (Contact.Agree Q)) x y i a) ∧
    (∀ x y a, V x y a ↔ CellAction Q (CalSecond (Contact.Agree Q)) x y i a) := by
  constructor
  · intro t
    exact ⟨(act_unit s zero).mp ⟨U,V,t⟩,fun x y a => (act_read t x y a).1.symm,
      fun x y a => (act_read t x y a).2.symm⟩
  rintro ⟨hit,u,v⟩
  obtain ⟨_,_,t⟩ := (act_unit s zero).mpr hit
  exact cancel_graph t (fun x y a => (u x y a).trans (act_read t x y a).1)
    (fun x y a => (v x y a).trans (act_read t x y a).2)

/-- The entire response, including its output argument, survives
    a change of input presentation. -/
theorem act_presentation (s : rax_solution Q e K L)
    (side : Equivalent R (Links K) ∨ Equivalent R (Links L)) :
    ∀ x y p z,
    (CellAction Q (CalFirst (Contact.Agree Q)) x y p z ↔ CellAction R (CalFirst (Contact.Agree R)) x y p z) ∧
    (CellAction Q (CalSecond (Contact.Agree Q)) x y p z ↔ CellAction R (CalSecond (Contact.Agree R)) x y p z) := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨⟨_,v⟩,_,mul⟩ := hs_exact_frame_return w k l side
  have t := (hs_input_faces s).mpr side
  intro x y p z
  have a := act_cell s (ra_origin w) x y p z
  have b := act_cell t (ra_origin v) x y p z
  exact ⟨a.1.trans ((exists_congr fun _ => and_congr Iff.rfl (mul _ _ _)).trans b.1.symm),
    a.2.trans ((exists_congr fun _ => and_congr Iff.rfl (mul _ _ _)).trans b.2.symm)⟩

#print axioms act_apply
#print axioms act_total
#print axioms act_read
#print axioms act_criterion
#print axioms act_presentation
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
