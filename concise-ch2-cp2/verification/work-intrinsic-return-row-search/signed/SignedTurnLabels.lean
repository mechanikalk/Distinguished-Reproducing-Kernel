import SignedColumnCriterion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Select just the two rows exchanged by the adjoint and reciprocal.
    The split is proved on row tests, with no decision for equality of names. -/
theorem hs_turn_labels (w : rw_marked Q e o f M D P)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e) (ne : ¬ SameRow Q i j)
    (labels : ∀ z, B z ↔ SameRow Q z i ∨ SameRow Q z j) :
    (∀ z, B z ∨ ¬ B z) ∧
    (∀ {z}, am_star Q e o z z → ¬ B z) ∧
    (∀ {a b}, ac_recip Q e o a b → (B a ↔ B b)) ∧
    (∀ {a b}, SameRow Q a b → (B a ↔ B b)) ∧
    (∀ {a b}, am_star Q e o a b → (B a ↔ B b)) := by
  have ji := am_star_rev w ij
  have rev : ac_recip Q e o i j := .inr unit
  have inv {a b} (ab : ac_recip Q e o a b) (h : B a) : B b :=
    (labels b).mpr (((labels a).mp h).elim
      (fun ai => .inr (ac_recip_unique w ab rev ai))
      (fun aj => .inl (ac_recip_unique w ab (hs_inverse_flip w rev) aj)))
  have adj {a b} (ab : am_star Q e o a b) (h : B a) : B b :=
    (labels b).mpr (((labels a).mp h).elim
      (fun ai => .inr (am_star_congr w ab ij ai))
      (fun aj => .inl (am_star_congr w ab ji aj)))
  have move {a b} (ab : SameRow Q a b) (h : B a) : B b :=
    (labels b).mpr (((labels a).mp h).imp (am_trans (am_rev ab)) (am_trans (am_rev ab)))
  refine ⟨?_,?_,fun ab => ⟨inv ab,inv (hs_inverse_flip w ab)⟩,
    fun ab => ⟨move ab,move (am_rev ab)⟩,fun ab => ⟨adj ab,adj (am_star_rev w ab)⟩⟩
  · intro z
    rcases hs_row_cases w z i with h|p
    · exact .inl ((labels z).mpr (.inl h))
    rcases hs_row_cases w z j with h|q
    · exact .inl ((labels z).mpr (.inr h))
    exact .inr (fun g => ((labels z).mp g).elim p q)
  intro z zz h
  rcases (labels z).mp h with zi|zj
  · exact ne (am_trans (am_rev zi) (am_star_congr w zz ij zi))
  exact ne (am_trans (am_rev (am_star_congr w zz ji zj)) zj)

/-- At 1+x=i the direct response is i cubed, the opposite phase.
    The partner reads its inverse at the opposite input. -/
theorem hs_turn_entry (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ii : am_mul Q e o i i n) (ij : am_mul Q e o i n j)
    (ji : am_mul Q e o j i e) :
    ∃ x y, Aligned Q e x ∧ IntrinsicSum Q x y o ∧ K x e j ∧ L y e i := by
  obtain ⟨x,ex⟩ := (an_group w).reversible.onto e i
  obtain ⟨y,xy,_⟩ := (an_group w).inverse x
  have rx := az_diff_axis w am_unit (ad_axis w ii) ex
  have k : ac_compact Q e o x e j := ⟨x,ap_scalar w rx,i,n,ex,ii,ij⟩
  exact ⟨x,y,rx,xy,(first x e j).mpr k,
    (second y e i).mpr ((hs_opposite_cells w (an_swap w xy)).mpr ⟨j,k,.inr ji⟩)⟩

/-- The cube of the double unit is fixed under the adjoint and is
    distinct from zero and both signs of the unit. -/
theorem hs_double_cube (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o) :
    ∃ d a, IntrinsicSum Q e e d ∧ hs_cube Q e o d a ∧ am_star Q e o a a ∧
      ¬ SameRow Q a o ∧ ¬ SameRow Q a e ∧ ¬ SameRow Q a n := by
  obtain ⟨d,rd,ee,_⟩ := ah_sum w am_unit am_unit
  have sd := ap_star_add w am_star_one am_star_one ee ee
  have pos := ro_add w (ro_unit w).1 (ro_unit w).1 ee
  have live : ¬ SameRow Q d o := fun h => an_not_two w ((ag_rows w am_refl am_refl h).mp ee)
  obtain ⟨b,dd,_⟩ := am_total w rd d
  obtain ⟨a,db,_⟩ := am_total w rd b
  have sa := ac_star_product w sd (ac_star_product w sd sd dd dd) db db
  refine ⟨d,a,ee,⟨b,dd,db⟩,sa,aq_live w db live (aq_live w dd live live),?_,?_⟩
  · intro ae
    have de := hs_real_cube w sd am_star_one ⟨b,dd,am_move w db am_refl am_refl ae⟩
      ⟨e,am_one_left,am_one_left⟩
    exact am_one_live w ((an_group w).cancel ee ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2 de)
  intro an'
  have dn := hs_real_cube w sd (an_self w en) ⟨b,dd,am_move w db am_refl am_refl an'⟩
    ⟨e,(an_left w en).mpr (an_swap w en),am_one_right w (an_axis w en).1⟩
  exact am_one_live w (ro_proper w (ro_unit w).1 pos ((ag_rows w am_refl dn am_refl).mpr en)).1

/-- At the doubled phase the compact cube is still nonreal, but it
    lies outside the two selected rows. This excludes a global transpose. -/
theorem hs_untouched_skew (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n) (ij : am_mul Q e o i n j)
    (opp : IntrinsicSum Q i j o) (s : am_star Q e o i j)
    (unit : am_mul Q e o i j e) (ne : ¬ SameRow Q i j) :
    ∃ x r, Aligned Q e x ∧ K x e r ∧ ¬ K e x r ∧ ¬ SameRow Q r i ∧ ¬ SameRow Q r j := by
  obtain ⟨d,a,ee,cube,sa,na,ae,an'⟩ := hs_double_cube w en
  have ra := am_star_axis w sa
  have ri := ad_axis w ii
  have rj := am_star_axis w (am_star_rev w s)
  have nj : ¬ SameRow Q j o := fun h => am_one_live w ((am_zero w unit).mpr (.inr h))
  obtain ⟨u,di,_⟩ := am_total w (an_sum_axis w am_unit am_unit ee) i
  obtain ⟨r,aj,_⟩ := am_total w ra j
  obtain ⟨t,ai,_⟩ := am_total w ra i
  obtain ⟨x,ex⟩ := (an_group w).reversible.onto e u
  have rx := az_diff_axis w am_unit (am_closed w di ri) ex
  obtain ⟨b,uu,ub⟩ := hs_cube_product w cube ⟨n,ii,ij⟩ di aj
  have k : ac_compact Q e o x e r := ⟨x,ap_scalar w rx,u,b,ex,uu,ub⟩
  have ja := aq_comm w aj rj
  refine ⟨x,r,rx,(first _ _ _).mpr k,?_,?_,?_⟩
  · intro h
    have sr := (ac_hermitian w).1 k ((first _ _ _).mp h)
    have rt := am_star_congr w sr (ac_star_product w sa (am_star_rev w s) aj ai) am_refl
    exact ne (am_rev ((am_cancel w na aj ai).mpr rt))
  · intro h
    have jn := (an_right w en rj).mpr (an_swap w opp)
    exact an' ((am_cancel w nj ja jn).mpr h)
  intro h
  exact ae ((am_cancel w nj ja (am_one_right w rj)).mpr h)

#print axioms hs_turn_labels
#print axioms hs_turn_entry
#print axioms hs_double_cube
#print axioms hs_untouched_skew
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
