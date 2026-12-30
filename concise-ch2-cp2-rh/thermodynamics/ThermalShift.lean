import ThermalConvergence

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Failure of contraction means every power of R is at least one. -/
theorem thermal_nofall (w : rw_marked Q e o f M D P)
    (pr : ro_positive Q e o R) (hot : ¬ ro_less Q e o R e) (rk : rpow_at Q e o R k a) :
    ∃ l, IntrinsicSum Q e l a ∧ ro_real_square Q e o l := by
  have base : SameRow Q e a → ∃ l, IntrinsicSum Q e l a ∧ ro_real_square Q e o l :=
    fun ea => ⟨o,(rc_add_zero w am_refl).mpr ea,ro_zero⟩
  rcases ro_cases w k with ko|nk
  · exact base (am_rev ((rpow_zero_iff w rk.1 ko).mp rk))
  rcases ro_total w (ro_self w pr.1) am_star_one with eq|lt|gt
  · exact base (rpow_congr w (rpow_unit w (rpow_count rk)) rk (am_rev eq) am_refl)
  · exact False.elim (hot lt)
  obtain ⟨l,pl,el⟩ := rpow_above w gt rk nk
  exact ⟨l,el,pl.1⟩

/-- The two orders of composition give W(k+j) = R^k W(j) + S^j W(k).
    Thus the weighted term at k+j contains the scaled term at j and
    an explicitly measured nonnegative excess. -/
theorem thermal_shift_term (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (sr : ro_less Q e o S R)
    (rk : rpow_at Q e o R k a) (sk : rpow_at Q e o S k b)
    (rj : rpow_at Q e o R j r) (sj : rpow_at Q e o S j s)
    (sw : IntrinsicSum Q s W r) (qp : am_mul Q e o q W p)
    (kj : IntrinsicSum Q k j i) :
    ∃ x y z t v u, rpow_at Q e o R i x ∧ rpow_at Q e o S i y ∧
      IntrinsicSum Q y z x ∧ am_mul Q e o q z t ∧ am_mul Q e o a p v ∧
      IntrinsicSum Q v u t ∧ ro_real_square Q e o u := by
  have ra := rpow_axis w rk
  have rs := rpow_axis w sj
  obtain ⟨x,ar,_⟩ := am_total w ra r
  obtain ⟨y,bs,_⟩ := am_total w (rpow_axis w sk) s
  obtain ⟨z,yz⟩ := (an_group w).reversible.onto y x
  obtain ⟨c,bc⟩ := (an_group w).reversible.onto b a
  obtain ⟨d,h,aw,sc,dh⟩ := thermal_cross w bc sw rs ra bs ar yz
  have nc := (thermal_term_sign w ps sr rk sk bc).1
  have nh := ro_product w (rpow_positive w ps sj).1 nc sc
  obtain ⟨t,qt,_⟩ := am_total w (ad_axis w qp) z
  obtain ⟨v,qv,_⟩ := am_total w (ad_axis w qp) d
  obtain ⟨u,qu,_⟩ := am_total w (ad_axis w qp) h
  exact ⟨x,y,z,t,v,u,rpow_add w rk rj kj ar,rpow_add w sk sj kj bs,yz,qt,
    raq_cross w qp aw qv,ag_distrib w dh qv qu qt,ro_product w pq.1 nh qu⟩

/-- Concatenation of any two finite blocks gives A(k+n) ≥ A(k) + R^k A(n).
    The proof constructs the longer measured sum for every positive R. -/
theorem thermal_shift_sum (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (sr : ro_less Q e o S R)
    (rk : rpow_at Q e o R k a) (first : ShellSum Q e o q R S k A)
    (second : ShellSum Q e o q R S n B) :
    ∃ i T U h Y, rc_count Q e o i ∧ IntrinsicSum Q k n i ∧ ShellSum Q e o q R S i T ∧
      am_mul Q e o a B Y ∧ IntrinsicSum Q A Y U ∧ IntrinsicSum Q U h T ∧
      ro_real_square Q e o h := by
  have ck := rpow_count rk
  have ra := rpow_axis w rk
  obtain ⟨b,_,sk,_⟩ := rpow_total w (am_star_axis w (ro_self w ps.1)) ck
  refine second (fun j v => ∃ i T U h Y, rc_count Q e o i ∧ IntrinsicSum Q k j i ∧
    ShellSum Q e o q R S i T ∧ am_mul Q e o a v Y ∧ IntrinsicSum Q A Y U ∧
    IntrinsicSum Q U h T ∧ ro_real_square Q e o h) ?_ ?_
  · intro j v jo vo
    have ao : IntrinsicSum Q A o A := (rc_add_zero w am_refl).mpr am_refl
    exact ⟨k,A,A,o,o,ck,(rc_add_zero w jo).mpr am_refl,first,
      am_move w (am_zero_right w ra) am_refl (am_rev vo) am_refl,ao,ao,ro_zero⟩
  rintro j j' u v r s W p ⟨i,T,U,h,Y,ci,kj,prev,ay,au,uh,nh⟩ jj rj sj sw qp up
  obtain ⟨x,y,z,t,l,d,ri,si,yz,qt,al,ld,nd⟩ := thermal_shift_term w pq ps sr rk sk rj sj sw qp kj
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨i',ii⟩ := total i e
  obtain ⟨T',tt⟩ := total T t
  obtain ⟨U',uu⟩ := total U l
  obtain ⟨h',hh⟩ := total h d
  obtain ⟨Y',av,_⟩ := am_total w ra v
  exact ⟨i',T',U',h',Y',rc_succ ci ii,(rc_add_step w jj kj).mpr ii,
    fun F base step => step i i' T T' x y z t (prev F base step) ii ri si yz qt tt,
    av,az_rotate w au (ag_distrib w up ay al av) uu,raq_medial w uh ld uu hh tt,ro_add w nh nd hh⟩

#print axioms thermal_nofall
#print axioms thermal_shift_term
#print axioms thermal_shift_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
