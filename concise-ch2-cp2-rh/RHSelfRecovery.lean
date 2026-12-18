import RHSelfCrossing

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Recover a reversible unit change and separation by two readings
    before any four-cycle, placement, scalar operations or field. -/
theorem self_separate (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (whole : WholeReading Q e) (rot : hs_perp_motion Q R) (fe : R f e) (zero : Origin Q o)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (witness : ∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) :
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧
    (∃ T, Slide Q f T ∧ T o e) ∧ (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) := by
  have fibre := self_fibre sym loop whole rot fe zero test point
  have cover := local_cover sym loop whole rot fe fibre
  have cross := self_cross sym loop whole rot fe zero point witness
  have total := (local_total_iff sym loop whole rot fe cover).mpr cross
  have step := local_axial sym loop whole rot fe cover total
    (fun {_ _} h => (frame_directional sym).mp (show Contact.Agree Q f _ _ from
      h.elim (fun _ l => l.2.2.1))) test
  obtain ⟨d,de,df⟩ := cross f (.inl (fun _ => Iff.rfl))
    (fun z => z f ((rot.1.edge fe fe).mpr loop))
  have oe : LocalStep Q e f o e := ⟨d,de,df,local_origin sym loop zero rot fe⟩
  exact ⟨local_separate sym loop whole rot fe fibre zero step oe,
    ⟨_,local_slide sym loop zero rot fe whole cover step oe,e,oe,am_refl⟩,
    ⟨_,d,step,⟨d,de,df,local_hit sym loop zero rot fe de df⟩,de⟩⟩

/-- A blank diagonal at a contact would lose that point when tested
    in its own direction. The same comparison gives the cycle and
    the change, with no cyclic motion among the hypotheses. -/
theorem self_cycle (equal : ∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a)
    (point : ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k)
    (witness : ∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t)
    (rot : hs_perp_motion Q R) (fe : R f e)
    (test : ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    (∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y) ∧ (∃ M y, ContactForward Q f M ∧ M f y ∧ Q y e) := by
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp equal
  have run := ((raw_whole sym loop).mp whole).1
  obtain ⟨o,zero⟩ := contact_empty sym loop rot fe run (raw_projection sym loop whole)
  obtain ⟨both,⟨T,slide,oe⟩,move⟩ := self_separate sym loop whole rot fe zero test point witness
  have cover := local_cover sym loop whole rot fe (fun x => (local_polar sym loop whole rot fe both x).mp)
  refine ⟨(early_cycle sym loop zero rot fe whole cover both slide oe).mp ?_,both,move⟩
  intro x a xe read blank
  have miss := early_diag_silent sym loop blank rot fe run cover xe read
  have same := (frame_directional sym).mpr miss
  have row := (point x a).mpr ⟨.inr (fun ⟨t,_,at'⟩ => blank t at'),fun t xt => (same t xt).symm⟩
  exact blank e ((row e).mpr xe)

/-- Placement is obtained after recovering the two-direction geometry
    and the cycle. No earlier chart or marked-plane predicate is used. -/
theorem self_recover (h : (∀ x y, ∃ p q u v, RawRead Q e p q u ∧ RawRead Q e q p v ∧
      (Q y x ↔ RawRead Q e v u e) ∧
      ∀ a, (Contact.A Q e a ∧ Contact.Match Q x y e a) ↔ RawRead Q e v u a) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    (∀ k x, ¬ CalAxis (Contact.Agree Q) k x → ∃ t, Q k t ∧ Q x t) ∧
    ∃ R f, hs_perp_motion Q R ∧ R f e ∧
    ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    DirectionTests Q e := by
  obtain ⟨equal,point,witness,_,_,rot,fe,test⟩ := h
  obtain ⟨sym,loop,whole⟩ := self_return_iff.mp equal
  obtain ⟨cycle,both,_,_,m,fy,ye⟩ := self_cycle equal point witness rot fe test
  obtain ⟨sep,move⟩ := early_orbit loop cycle
  obtain ⟨j,ej⟩ := rot.1.left e
  exact early_recover sym loop whole (contact_transport rot.1) fe ej ((rot.1.edge ej ej).mp loop)
    (fun x u xu y yx => rot.2 x u xu y (frame_direction.mp yx)) both m fy ye sep move

#print axioms self_separate
#print axioms self_cycle
#print axioms self_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
