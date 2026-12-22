import OPFocusCube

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

/-- Each distinct prime of C costs at least one copy of r when
    σ(C)=r^k. After removing a full power, the other prime rows
    survive and the new reading is a strictly smaller power. -/
theorem op_focus_few {C : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a)
    (read : DivisorRead Q e o C c a) : OPFew Q e o C k := by
  refine ⟨rpow_count pow,?_⟩
  intro S H W prod all
  refine op_row_induct prod (fun U i _ => ∀ n c a k, rpow_at Q e o r k a →
    DivisorRead Q e o n c a → (∀ p, U p → CountPrime Q e o p ∧ CountDvd Q e o p n) →
    Within Q e o i k) ?_ ?_ C c a k pow read all
  · intro _ _ _ _ io _ _ _ _ k rk _ _
    exact ⟨k,rpow_count rk,an_swap w ((rc_add_zero w io).mpr am_refl)⟩
  intro U V p i j _ _ up _ drop old ih ij _ n c a k rk scan keep
  obtain ⟨hp,pn⟩ := keep p up
  obtain ⟨t,y,m,h,b,l,u,_,py,ym,free,power,base,_,bu⟩ := op_split_read w hp scan
  obtain ⟨hy,_,hb⟩ := count_read_counts w power.2
  obtain ⟨hm,_,hu⟩ := count_read_counts w base.2
  have ub := aq_comm w bu (cd_axis w hu)
  obtain ⟨x,rx⟩ := op_local_factor w hr rk hu ⟨b,hb,ub⟩
  have sub : ∀ q, V q → CountPrime Q e o q ∧ CountDvd Q e o q m := by
    intro q vq
    obtain ⟨uq,diff⟩ := (drop q).mp vq
    obtain ⟨hq,qn⟩ := keep q uq
    have miss := (multiplicity_power w hp py q).2 (fun pq => diff (am_rev pq))
    exact ⟨hq,(count_euclid w hq hy hm ym qn).resolve_left
      (fun qy => (multiplicity_support w hq miss).mp qy am_refl)⟩
  have ix := ih m l u x rx base sub
  have ne : ¬ SameRow Q b e := by
    intro be
    have nm := am_congr w ym am_one_left (op_unit_read w power be) am_refl
    exact free (cd_move w pn am_refl nm)
  obtain ⟨ha,na⟩ := tally_input w ((multiplicity_power w hr rk r).1 am_refl)
  have ua := cd_drop w hu hb na ub ne
  have no := (multiplicity_power w hr rx r).1 am_refl
  have xk := (op_bound w (rpow_count rk) (rpow_count rx)).resolve_left (fun kx =>
    read_no_back w ua (divisor_within w ha (tally_input w no).2
      ((multiplicity_power_test w hr no rk).mpr kx)))
  exact op_many_succ w (op_limit_strict w (op_row_counts w old).1 (rpow_count rk) ix xk) ij

/-- The selected prime rows are among those counted against k. -/
theorem op_focus_count {C H : X} (w : rw_marked Q e o f M D P)
    (hr : CountPrime Q e o r) (pow : rpow_at Q e o r k a) (read : DivisorRead Q e o C c a)
    (rows : OPFocusRows Q e o d r C H) : Within Q e o H k := by
  obtain ⟨_,S,W,_,_,prod,all⟩ := rows
  exact (op_focus_few w hr pow read).2 S H W prod (fun q sq => ⟨(all q sq).1,(all q sq).2.1⟩)

#print axioms op_focus_few
#print axioms op_focus_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
