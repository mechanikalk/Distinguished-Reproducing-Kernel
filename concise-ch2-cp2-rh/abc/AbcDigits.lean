import AbcGroupHeight

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f b g h : X}

/-- The leading digit is positive and has degree zero. Each further
    digit is the remainder on dividing the new count by the base,
    with the preceding count as quotient. -/
def AbcDigits (Q : X → X → Prop) (e o b g h : X) : Prop :=
  ∀ S : X → X → Prop,
    (∀ x j, rc_count Q e o x → (¬ SameRow Q x o) → Smaller Q e o x b →
      SameRow Q j o → S x j) →
    (∀ q x j k r, S q j → IntrinsicSum Q j e k → CountDivision Q e o b x q r → S x k) →
    S g h

theorem abc_digits_base_live (w : rw_marked Q e o f M D P)
    (eb : Smaller Q e o e b) : ¬ SameRow Q b o :=
  fun bo => read_no_back w eb ⟨e,count_one w,an_swap w ((rc_add_zero w bo).mpr am_refl)⟩

/-- Remove the last digit. A nonzero quotient is strictly smaller
    than the dividend since the base exceeds the unit. -/
theorem abc_digits_exists (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o) :
    ∃ h, AbcDigits Q e o b g h := by
  refine row_count_descent w (fun x => (¬ SameRow Q x o) → ∃ j, AbcDigits Q e o b x j)
    ?_ hg ng
  intro x hx ih nx
  obtain ⟨q,r,div⟩ := residue_exists w hx hb (abc_digits_base_live w eb)
  obtain ⟨hq,hr,rb,p,bq,pr⟩ := div
  rcases hs_row_cases w q o with qo|nq
  · have po := (am_zero w bq).mpr (.inr qo)
    have rx := (rc_add_zero w po).mp (an_swap w pr)
    obtain ⟨a,ha,na,ra⟩ := rb
    have xb : Smaller Q e o x b := ⟨a,ha,na,(ag_rows w rx am_refl am_refl).mp ra⟩
    exact ⟨o,fun _ start _ => start x o hx nx xb am_refl⟩
  have rq := cd_axis w hq
  have qp := (abc_dilate w (count_one w) hb hq nq (am_one_right w rq) (aq_comm w bq rq)).mp eb
  have qx := (abc_order w hx hq).resolve_left
    (fun xq => read_no_back w qp (within_trans w ⟨r,hr,pr⟩ xq))
  obtain ⟨j,prev⟩ := ih q hq qx nq
  obtain ⟨k,jk⟩ := (an_group w).reversible.toProbeSum.total j e
  exact ⟨k,fun S start step => step q x j k r (prev S start step) jk ⟨hq,hr,rb,p,bq,pr⟩⟩

/-- A degree h expansion lies between the hth power of the base
    and the next power, with the upper endpoint excluded. -/
theorem abc_digits_range (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (digits : AbcDigits Q e o b g h) :
    rc_count Q e o h ∧ ∃ u v, rpow_at Q e o b h u ∧ am_mul Q e o b u v ∧
      Within Q e o u g ∧ Smaller Q e o g v := by
  have rb := cd_axis w hb
  have plus := (an_group w).reversible.toProbeSum.total
  refine digits (fun x j => rc_count Q e o j ∧
    ∃ u v, rpow_at Q e o b j u ∧ am_mul Q e o b u v ∧ Within Q e o u x ∧
      Smaller Q e o x v) ?_ ?_
  · intro x j hx nx xb jo
    obtain ⟨a,ha,ae⟩ := (rc_cases hx).resolve_left nx
    exact ⟨rc_null jo,e,b,rpow_null rb jo am_refl,am_one_right w rb,⟨a,ha,an_swap w ae⟩,xb⟩
  rintro q x j k r ⟨hj,u,v,bj,bu,uq,⟨d,hd,nd,qd⟩⟩ jk
    ⟨hq,hr,⟨a,ha,na,ra⟩,p,bq,pr⟩
  have hk := rc_succ hj jk
  have bk := rpow_succ bj jk bu
  obtain ⟨l,kl⟩ := plus k e
  obtain ⟨t,bl,_⟩ := abc_power w hb (abc_digits_base_live w eb) (rc_succ hk kl)
  have bv := (rpow_step w bk kl).mp bl
  have vp := abc_mul_mono w hb hq (abc_within_self w b) uq bu bq
  refine ⟨hk,v,t,bk,bv,within_trans w vp ⟨r,hr,pr⟩,?_⟩
  obtain ⟨i,hi,ie⟩ := (rc_cases hd).resolve_left nd
  obtain ⟨m,hm,bi⟩ := cd_mul w hb hi
  obtain ⟨n,_,bd⟩ := cd_mul w hb hd
  have bm := ag_distrib w (an_swap w ie) (am_one_right w rb) bi bd
  have pn := ag_distrib w qd bq bd bv
  obtain ⟨s,as'⟩ := plus a m
  have rs := az_rotate w ra as' bm
  have sx := az_rotate w (an_swap w rs) (an_swap w pr) (an_swap w pn)
  refine ⟨s,count_add w ha hm as',?_,an_swap w sx⟩
  intro so
  exact na (ro_proper w (roc_nonnegative w ha) (roc_nonnegative w hm)
    ((ag_rows w am_refl am_refl so).mp as')).1

#print axioms AbcDigits
#print axioms abc_digits_base_live
#print axioms abc_digits_exists
#print axioms abc_digits_range
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
