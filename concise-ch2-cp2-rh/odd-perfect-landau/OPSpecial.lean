import OPClasses

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Once the complementary reading is odd, every prime outside the
    selected row has even multiplicity at the original endpoint. -/
theorem op_only (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (hp : CountPrime Q e o p) (pow : rpow_at Q e o p k a)
    (am : am_mul Q e o a m n) (base : DivisorRead Q e o m j u)
    (om : ¬ CountDvd Q e o d m) (ou : ¬ CountDvd Q e o d u)
    (hq : CountPrime Q e o q) (tl : CountMultiplicity Q e o q n l)
    (qp : ¬ SameRow Q q p) : CountDvd Q e o d l := by
  have hd := rc_succ (count_one w) two
  obtain ⟨r,tr⟩ := tally_exists w (hit_weight w q) (count_read_counts w base.2).1 base.1
  have ar := (multiplicity_power w hp pow q).2 (fun pq => qp (am_rev pq))
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) r).1
  have rl := tally_unique w (hit_weight w q) (tally_product w ar tr am zero) tl
  have dr := (cd_decide w hd (tally_output w (hit_weight w q) tr)).resolve_right
    (fun miss => ou (op_supplies w two base om hq tr miss))
  exact cd_move w dr am_refl rl

/-- Any odd endpoint whose sum has precisely one factor of two
    selects one prime with odd multiplicity. Its complement is a
    square, and both the prime and the exponent are one modulo four. -/
theorem op_shape (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d)
    (three : IntrinsicSum Q d e t) (four : IntrinsicSum Q t e l)
    (read : DivisorRead Q e o n c s) (odd : ¬ CountDvd Q e o d n)
    (ds : CountDvd Q e o d s) (once : ¬ CountDvd Q e o l s) :
    ∃ p k a m y h b j u r, CountPrime Q e o p ∧ CountMultiplicity Q e o p n k ∧
      (¬ CountDvd Q e o d k) ∧ CongruentCount Q e o l p e ∧ CongruentCount Q e o l k e ∧
      TurnRoot Q e o p ∧ rpow_at Q e o p k a ∧ am_mul Q e o a m n ∧
      (¬ CountDvd Q e o p m) ∧ rc_count Q e o y ∧ am_mul Q e o y y m ∧
      DivisorRead Q e o a h b ∧ DivisorRead Q e o m j u ∧
      rc_count Q e o r ∧ am_mul Q e o d r b ∧
      ∀ q i, CountPrime Q e o q → CountMultiplicity Q e o q n i →
        ((¬ CountDvd Q e o d i) ↔ SameRow Q q p) := by
  have hd := rc_succ (count_one w) two
  obtain ⟨z,hz,dz⟩ := id ds
  have oz : ¬ CountDvd Q e o d z := by
    rintro ⟨v,hv,dv⟩
    exact once ⟨v,hv,am_compose w (op_four w two three four) dv dz⟩
  have zz := ad_right w (an_group w) two am_one_left am_one_left dz
  obtain ⟨p,i,hp,ti,oi⟩ := op_even_source w two read odd ds
  obtain ⟨k,a,m,h,b,j,u,tk,pow,am,free,power,base,_,bu⟩ := op_split_read w hp read
  have ki := tally_unique w (hit_weight w p) tk ti
  have ok : ¬ CountDvd Q e o d k := fun dk => oi (cd_move w dk am_refl ki)
  have pn := (multiplicity_support w hp tk).mpr (fun ko => ok (cd_zero w hd ko))
  have op' : ¬ CountDvd Q e o d p := fun dp => odd (cd_trans w dp pn)
  have db := (op_power_parity w two hp op' pow power).mpr ok
  have hu := (count_read_counts w base.2).2.2
  obtain ⟨ou,r,hr,dr,_,or'⟩ := op_half w two hz oz zz hu bu db
  have miss : ¬ CountDvd Q e o l b := fun lb => or'
    (op_unscale w (roc_live w (count_one w) two) hd (op_four w two three four) dr lb)
  obtain ⟨pe,ke,root⟩ := op_both_classes w two three four hp op' pow power db miss
  have hm := (count_read_counts w base.2).1
  have ha := (count_read_counts w power.2).1
  have om : ¬ CountDvd Q e o d m := fun dm =>
    odd (cd_trans w dm ⟨a,ha,aq_comm w am (cd_axis w hm)⟩)
  obtain ⟨y,hy,yy⟩ := (op_square_read w two base om).mp ou
  refine ⟨p,k,a,m,y,h,b,j,u,r,hp,tk,ok,pe,ke,root,pow,am,free,hy,yy,power,base,
    hr,dr,?_⟩
  intro q l' hq tl
  constructor
  · intro ol
    exact (hs_row_cases w q p).resolve_right
      (fun qp => ol (op_only w two hp pow am base om ou hq tl qp))
  intro qp even
  have same := tally_unique w (hit_weight w p) (multiplicity_move w tl qp) tk
  exact ok (cd_move w even am_refl same)

#print axioms op_only
#print axioms op_shape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
