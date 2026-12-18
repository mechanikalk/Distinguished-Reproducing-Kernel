import RHZonalRational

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

/-- Multiplying a denominator by a count preserves every integer
    already obtained by clearing. -/
theorem zr_enlarge (w : rw_marked Q e o f M D P) (hd : rc_count Q e o d)
    (da : am_mul Q e o d a b) (hn : Whole Q e o n) (ax : am_mul Q e o a x n) :
    ∃ y, Whole Q e o y ∧ am_mul Q e o b x y := by
  obtain ⟨y,dn,_⟩ := am_total w (ad_axis w da) n
  exact ⟨y,whole_mul w (.inl hd) hn dn,am_compose w da ax dn⟩

/-- Any finite enumeration of rational entries admits a simultaneous
    nonzero denominator. The empty enumeration starts with the unit. -/
theorem zr_index_denominator (w : rw_marked Q e o f M D P) {ι : Type}
    {I : ι → Prop} {H : (ι → X → Prop) → X → Prop} {A : ι → X → Prop}
    (sum : IndexSum Q o I H)
    (entries : ∀ j, I j → ∃ a, ZRational Q e o a ∧ ∀ b, A j b → b = a) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ j a, I j → A j a → ∃ x, Whole Q e o x ∧ am_mul Q e o d a x := by
  refine sum (fun S _ =>
    (∀ j, S j → ∃ a, ZRational Q e o a ∧ ∀ b, A j b → b = a) →
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ j a, S j → A j a → ∃ x, Whole Q e o x ∧ am_mul Q e o d a x) ?_ ?_ entries
  · exact fun _ => ⟨e,count_one w,am_one_live w,fun _ _ no => no.elim⟩
  intro S F i ih _ all
  obtain ⟨d,hd,nd,clear⟩ := ih (fun j hj => all j (.inl hj))
  obtain ⟨a,⟨b,n,hb,nb,hn,ba⟩,unique⟩ := all i (.inr rfl)
  obtain ⟨t,db,_⟩ := am_total w (am_star_axis w (rc_self w hd)) b
  refine ⟨t,count_mul w hd hb db,aq_live w db nd nb,?_⟩
  intro j v hj av
  rcases hj with old|eq
  · obtain ⟨m,hm,dv⟩ := clear j v old av
    exact zr_enlarge w hb (aq_comm w db (ad_axis w ba)) hm dv
  subst j
  cases unique v av
  exact zr_enlarge w hd db hn ba

/-- The count segment from zero through n supplies the enumeration
    for clearing all coefficients up to the indicated degree. -/
theorem zr_denominator (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    {A : X → X → Prop}
    (rat : ∀ j a, rc_count Q e o j → A j a → ZRational Q e o a)
    (single : ∀ j a b, rc_count Q e o j → A j a → A j b → a = b)
    (total : ∀ j, rc_count Q e o j → ∃ a, A j a)
    (hn : rc_count Q e o n) :
    ∃ d, rc_count Q e o d ∧ ¬ SameRow Q d o ∧
      ∀ j a, rc_count Q e o j → Within Q e o j n → A j a →
        ∃ x, Whole Q e o x ∧ am_mul Q e o d a x := by
  obtain ⟨m,nm⟩ := (an_group w).reversible.toProbeSum.total n e
  obtain ⟨I,H,sum,seg,_⟩ := band_segment w pin hn nm
  have entries : ∀ j, I j → ∃ a, ZRational Q e o a ∧ ∀ b, A j b → b = a := by
    intro j hj
    have cj := ((seg j).mp hj).1
    obtain ⟨a,ja⟩ := total j cj
    exact ⟨a,rat j a cj ja,fun b jb => single j b a cj jb ja⟩
  obtain ⟨d,hd,nd,clear⟩ := zr_index_denominator w (A := A) sum entries
  exact ⟨d,hd,nd,fun j a cj jn => clear j a ((seg j).mpr ⟨cj,jn⟩)⟩

#print axioms zr_enlarge
#print axioms zr_index_denominator
#print axioms zr_denominator
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
