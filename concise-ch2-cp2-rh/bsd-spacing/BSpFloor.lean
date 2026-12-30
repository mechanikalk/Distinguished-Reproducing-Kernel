import BSpAbel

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

theorem bsp_compare (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (hs : Whole Q e o s) : Within Q e o t s ∨ Smaller Q e o s t := by
  rcases hs with hs|⟨a,ha,as'⟩
  · obtain ⟨b,hb,tb|sb⟩ := rc_distance w ht hs
    · exact .inl ⟨b,hb,tb⟩
    rcases hs_row_cases w b o with bo|nb
    · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
        (am_rev ((rc_add_zero w bo).mp sb))⟩
    exact .inr ⟨b,hb,nb,sb⟩
  obtain ⟨b,at'⟩ := (an_group w).reversible.toProbeSum.total a t
  have hb := count_add w ha ht at'
  have sb := az_rotate w (an_swap w as') at'
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).1
  rcases hs_row_cases w b o with bo|nb
  · exact .inl ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w bo).mp sb))⟩
  exact .inr ⟨b,hb,nb,sb⟩

/-- Either an actual positive prefix falls below t or the lower
    bound survives the weighting with the exact total mass. -/
theorem bsp_floor (w : rw_marked Q e o f M D P) (ht : rc_count Q e o t)
    (mix : BSpMix Q e o F n l i a b) (ta : am_mul Q e o t a u) :
    (∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BOScan Q e o (BSpSlice Q e o F l) o d s ∧ Smaller Q e o s t) ∨ Within Q e o u b := by
  refine mix (fun _ x y => ∀ u, am_mul Q e o t x u →
    (∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BOScan Q e o (BSpSlice Q e o F l) o d s ∧ Smaller Q e o s t) ∨ Within Q e o u y)
    ?_ ?_ u ta
  · intro _ x y _ xo yo u tx
    exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_trans ((am_zero w tx).mpr (.inr xo)) (am_rev yo))⟩
  intro j d x y s r z a b hj ih jd dn scan hs _ hr _ rs xr yz u ta
  obtain ⟨v,tx,_⟩ := am_total w (cd_axis w ht) x
  rcases ih v tx with hit|⟨c,hc,vc⟩
  · exact .inl hit
  rcases bsp_compare w ht hs with le|lt
  · obtain ⟨p,_,tr⟩ := cd_mul w ht hr
    obtain ⟨q,hq,pq⟩ := be_mono w hr le (aq_comm w tr (cd_axis w hr)) rs
    obtain ⟨k,cq⟩ := (an_group w).reversible.toProbeSum.total c q
    exact .inr ⟨k,count_add w hc hq cq,bp_grid w vc pq yz (ag_distrib w xr tx tr ta) cq⟩
  exact .inl ⟨d,s,rc_succ hj jd,roc_live w hj jd,dn,scan,lt⟩

theorem bsp_below (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n) (hl : rc_count Q e o l)
    (cover : BACovers Q e o n l) (total : BOTotal Q e o (BODiv Q e o F) n v)
    (low : ∀ T x y, BOTotal Q e o (BAOnes Q e) n T →
      am_mul Q e o t T x → am_mul Q e o l v y → ¬ Within Q e o x y) :
    ∃ d s, rc_count Q e o d ∧ ¬ SameRow Q d o ∧ Within Q e o d n ∧
      BOScan Q e o (BSpSlice Q e o F l) o d s ∧ Smaller Q e o s t := by
  obtain ⟨T,first⟩ := (bk_at_data w (ba_ones w) hn).1 e (count_one w) (am_one_live w)
  obtain ⟨x,tx,_⟩ := am_total w (cd_axis w ht) T
  obtain ⟨y,ly,_⟩ := am_total w (cd_axis w hl) v
  exact (bsp_floor w ht (bsp_abel w data hn hl cover first total ly) tx).resolve_right
    (low T x y (ba_unit_at w hn first) tx ly)

#print axioms bsp_compare
#print axioms bsp_floor
#print axioms bsp_below
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
