import RHBallBound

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
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- Multiply two comparisons whose losses vanish together.
    The new loss is a·k+h·d when b=a+h and d=c+k. -/
theorem product_loss (w : rw_marked Q e o f M D P)
    (na : ro_real_square Q e o a) (pd : ro_positive Q e o d)
    (ac : am_mul Q e o a c i) (bd : am_mul Q e o b d j)
    (ah : IntrinsicSum Q a h b) (ck : IntrinsicSum Q c k d)
    (nh : ro_real_square Q e o h) (nk : ro_real_square Q e o k)
    (eq : SameRow Q h o → SameRow Q k o) :
    ∃ g, IntrinsicSum Q i g j ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  obtain ⟨l,ak,_⟩ := am_total w (ad_axis w ac) k
  obtain ⟨m,hd,_⟩ := am_total w (am_star_axis w (ro_self w nh)) d
  obtain ⟨u,ad,_⟩ := am_total w (ad_axis w ac) d
  obtain ⟨g,lm⟩ := (an_group w).reversible.toProbeSum.total l m
  have nl := ro_product w na nk ak
  have nm := ro_product w nh pd.1 hd
  refine ⟨g,az_rotate w (ag_distrib w ck ac ak ad) lm (ad_right w (an_group w) ah ad hd bd),
    ro_add w nl nm lm,?_,?_⟩
  · intro z
    have mo := (ro_proper w nl nm ((ag_rows w am_refl am_refl z).mp lm)).2
    exact ((am_zero w hd).mp mo).resolve_right pd.2
  intro ho
  exact am_trans (am_rev ((rc_add_zero w ((am_zero w hd).mpr (.inl ho))).mp lm))
    ((am_zero w ak).mpr (.inr (eq ho)))

theorem cube_loss (w : rw_marked Q e o f M D P)
    (na : ro_real_square Q e o a) (pb : ro_positive Q e o b)
    (ar : hs_cube Q e o a r) (bs : hs_cube Q e o b s)
    (ah : IntrinsicSum Q a h b) (nh : ro_real_square Q e o h) :
    ∃ g, IntrinsicSum Q r g s ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  obtain ⟨c,aa,ac⟩ := ar
  obtain ⟨d,bb,bd⟩ := bs
  obtain ⟨k,ck,nk,eq⟩ := product_loss w na pb aa bb ah ah nh nh (fun z => z)
  exact product_loss w na (ro_times w pb pb bb) ac bd ah ck nh nk eq.mpr

theorem inverse_positive (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (ax : am_mul Q e o a x e) : ro_positive Q e o x :=
  ⟨ro_quot w pa.1 (ro_unit w).1 pa.2 (am_reverse w ax),
    fun z => am_one_live w ((am_zero w ax).mpr (.inr z))⟩

/-- Taking reciprocals reverses the comparison. The loss is multiplied
    by the product of the reciprocals, which is strictly positive. -/
theorem inverse_loss (w : rw_marked Q e o f M D P)
    (pa : ro_positive Q e o a) (ax : am_mul Q e o a x e) (by' : am_mul Q e o b y e)
    (ah : IntrinsicSum Q a h b) (nh : ro_real_square Q e o h) :
    ∃ g, IntrinsicSum Q y g x ∧ ro_real_square Q e o g ∧ (SameRow Q g o ↔ SameRow Q h o) := by
  have px := inverse_positive w pa ax
  have py := inverse_positive w (ro_rise w nh pa (an_swap w ah)) by'
  have rx := ad_axis w (am_reverse w ax)
  have ry := ad_axis w (am_reverse w by')
  obtain ⟨p,xy,_⟩ := am_total w rx y
  have pp := ro_times w px py xy
  have ay := am_compose w (aq_comm w xy ry) (am_reverse w ax) (am_one_right w ry)
  have bx := am_compose w xy (am_reverse w by') (am_one_right w rx)
  obtain ⟨g,ph,_⟩ := am_total w (ad_axis w ay) h
  exact ⟨g,ag_distrib w ah ay ph bx,ro_product w pp.1 nh ph,
    fun z => ((am_zero w ph).mp z).resolve_left pp.2,fun z => (am_zero w ph).mpr (.inr z)⟩

theorem cube_adjoint (w : rw_marked Q e o f M D P) (star : am_star Q e o a b)
    (ar : hs_cube Q e o a r) (bs : hs_cube Q e o b s) : am_star Q e o r s := by
  obtain ⟨_,aa,ac⟩ := ar
  obtain ⟨_,bb,bd⟩ := bs
  exact ac_star_product w star (ac_star_product w star star aa bb) ac bd

theorem inverse_adjoint (w : rw_marked Q e o f M D P) (star : am_star Q e o a b)
    (ax : am_mul Q e o a x e) (by' : am_mul Q e o b y e) : am_star Q e o x y := by
  obtain ⟨z,_,xz,_⟩ := am_star_total w (ad_axis w (am_reverse w ax))
  obtain ⟨u,bz,_⟩ := am_total w (ad_axis w by') z
  have eu := am_star_congr w am_star_one (ac_star_product w star xz ax bz) am_refl
  have nb := fun t => am_one_live w ((am_zero w by').mpr (.inl t))
  exact am_star_move w xz am_refl ((am_cancel w nb bz by').mpr (am_rev eu))

#print axioms product_loss
#print axioms cube_loss
#print axioms inverse_positive
#print axioms inverse_loss
#print axioms cube_adjoint
#print axioms inverse_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
