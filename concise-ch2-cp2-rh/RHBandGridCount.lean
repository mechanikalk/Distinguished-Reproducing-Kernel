import RHBandGridLaws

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

variable {I : X → Prop} {H : (X → X → Prop) → X → Prop}

/-- A witnessed enumeration of exactly the count interval [0,l],
    carrying n as the sum of its unit entries. -/
def BandSegment (Q : X → X → Prop) (e o l n : X)
    (I : X → Prop) (H : (X → X → Prop) → X → Prop) :=
  IndexSum Q o I H ∧
  (∀ r, I r ↔ rc_count Q e o r ∧ Within Q e o r l) ∧
  H (fun _ x => x = e) n

/-- Run any further sum at the same time as the enumeration. -/
theorem band_segment_fold (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e n)
    (C : X → ((X → X → Prop) → X → Prop) → Prop)
    (first : C e (SumNext Q (fun _ z => z = o) o))
    (step : ∀ b m F, rc_count Q e o b → IntrinsicSum Q b e m →
      C b F → C m (SumNext Q F b)) :
    ∃ I H, BandSegment Q e o l n I H ∧ C n H := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  refine rc_induct hl (fun a => ∀ m, IntrinsicSum Q a e m → ∃ I H, BandSegment Q e o a m I H ∧ C m H) ?_ ?_ n le
  · intro a ao m ae
    have eq : a = o := pin (rw_exact pin (am_null w)) ao
    subst a
    have one := index_next (Q:=Q) (o:=o) (α:=o) index_empty (fun h => h)
    have me : m = e := pin (rw_exact pin am_unit) (g.single ae (zero e).1)
    subst m
    refine ⟨_,_,⟨one,?_,o,e,rfl,rfl,ae⟩,first⟩
    intro r
    constructor
    · rintro (h|eq)
      · exact h.elim
      subst r
      exact ⟨rc_null am_refl,o,rc_null am_refl,(zero o).2⟩
    rintro ⟨hr,d,hd,rd⟩
    exact .inr (pin (rw_exact pin (am_null w))
      (ro_proper w (roc_nonnegative w hr) (roc_nonnegative w hd) rd).1)
  intro a b ha ih ab m bm
  obtain ⟨I,H,⟨sum,all,card⟩,prev⟩ := ih b ab
  have hb := rc_succ ha ab
  have fresh : ¬ I b := by
    intro h
    obtain ⟨d,hd,bd⟩ := ((all b).mp h).2
    obtain ⟨t,ed⟩ := g.reversible.toProbeSum.total e d
    have to' := g.cancel (az_rotate w ab ed bd) (zero a).2 am_refl
    exact am_one_live w (ro_proper w (ro_unit w).1 (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl to').mp ed)).1
  refine ⟨_,_,⟨index_next sum fresh,?_,b,e,card,rfl,bm⟩,step b m H hb bm prev⟩
  intro r
  constructor
  · rintro (h|eq)
    · obtain ⟨hr,ra⟩ := (all r).mp h
      exact ⟨hr,within_trans w ra ⟨e,count_one w,ab⟩⟩
    subst r
    exact ⟨hb,o,rc_null am_refl,(zero b).2⟩
  rintro ⟨hr,v,hv,rv⟩
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · exact .inr (pin (rw_exact pin (am_star_axis w (rc_self w hb))) ((rc_add_zero w vo).mp rv))
  obtain ⟨t,rc⟩ := g.reversible.toProbeSum.total r c
  have ta := rc_injective w ((rc_add_step w cv rc).mp rv) ab am_refl
  exact .inl ((all r).mpr ⟨hr,c,hc,(ag_rows w am_refl am_refl ta).mp rc⟩)

theorem band_segment (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hl : rc_count Q e o l) (le : IntrinsicSum Q l e n) :
    ∃ I H, BandSegment Q e o l n I H := by
  obtain ⟨I,H,seg,_⟩ := band_segment_fold w pin hl le (fun _ _ => True) True.intro
    (fun _ _ _ _ _ h => h)
  exact ⟨I,H,seg⟩

/-- A constant read on the enumerated interval sums to that constant
    times the number of labels. -/
theorem band_constant (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (seg : BandSegment Q e o l n I H) (an' : am_mul Q e o a n t) :
    H (fun _ x => x = a) t := by
  refine index_mul w pin seg.1 seg.2.2 an' ?_
  intro i b c _ eq ac
  subst b
  have ra := ad_axis w ac
  exact pin (rw_exact pin ra) (am_congr w ac (am_one_right w ra) am_refl am_refl)

/-- Counting cells and summing the constant n over those same cells. -/
theorem band_counts (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (seg : BandSegment Q e o l n I H) (nn : am_mul Q e o n n d) (dn : am_mul Q e o d n t) :
    H (fun _ => H (fun _ x => x = e)) d ∧ H (fun _ => H (fun _ x => x = n)) t := by
  have row := band_constant w pin seg nn
  constructor
  · refine index_map seg.1 row ?_
    intro i b _ eq
    subst b
    exact seg.2.2
  refine index_map seg.1 (band_constant w pin seg dn) ?_
  intro i b _ eq
  subst b
  exact row

#print axioms BandSegment
#print axioms band_segment_fold
#print axioms band_segment
#print axioms band_constant
#print axioms band_counts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
