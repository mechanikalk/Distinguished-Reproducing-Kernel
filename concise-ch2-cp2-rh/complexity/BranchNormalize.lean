import BranchBalance

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {r p i : X}

/-- The sum vanishes precisely for the fixed inputs without a diagonal
    contact. This test occurs before choosing a witness. -/
theorem branch_regular (w : rw_marked Q e o f M D P)
    (live : ¬ SameRow Q x o) (xx : ap_value Q e o x x b)
    (hr : ro_positive Q e o r) (rr : am_mul Q e o r r b) (xr : IntrinsicSum Q x r y) :
    (¬ SameRow Q y o) ↔ (am_star Q e o x x → ro_real_square Q e o x) := by
  constructor
  · intro ny hx
    rcases rr_sign w hx with pos|⟨t,ht,xt⟩
    · exact pos
    obtain ⟨n,en,ne⟩ := (an_group w).inverse e
    have nt := (an_left w en).mpr xt
    have nz : ¬ SameRow Q t o := aq_live w nt (an_axis w en).2 live
    have tt := rr_square_product w ((an_left w en).mpr ne)
      (branch_axis_pair w hx xx) nt am_one_left
    have rt := branch_positive_eq w hr ⟨ht,nz⟩ rr tt am_refl
    exact (ny ((an_group w).single ((ag_rows w am_refl rt am_refl).mp xr) xt)).elim
  intro test yo
  have z := (ag_rows w am_refl am_refl yo).mp xr
  obtain ⟨u,rx⟩ := (an_group w).reversible.toProbeSum.total r x
  have zx := (ag_rows w am_refl am_refl ((an_group w).comm rx z)).mp rx
  have hx := branch_real_neg w (ro_self w hr.1) zx
  exact live (ro_proper w (test hx) hr.1 z).1

/-- Compute one row with two positive square roots. Only the vanishing
    case uses the given quarter turn. Neither case scans the two roots. -/
theorem branch_normalize (w : rw_marked Q e o f M D P)
    (ax : Aligned Q e x) (live : ¬ SameRow Q x o) (ai : Aligned Q e i) :
    ∃ a, (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
      IntrinsicSum Q x r y ∧
      ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
       (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
         ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y))) := by
  obtain ⟨b,xx,_⟩ := ap_total w x x
  have nz : ¬ SameRow Q b o := fun z =>
    live ((am_is_zero w).mp (aq_null w (ap_compat w xx am_refl am_refl z)))
  obtain ⟨r,hr,rr⟩ := branch_positive_root w ⟨ro_diag w xx,nz⟩
  obtain ⟨y,xr⟩ := (an_group w).reversible.toProbeSum.total x r
  rcases ro_cases w y with yo|ny
  · obtain ⟨s,hs,ss⟩ := branch_positive_root w hr
    obtain ⟨a,ia,_⟩ := am_total w ai s
    exact ⟨a,b,r,y,xx,hr,rr,xr,.inl ⟨yo,s,hs,ss,ia⟩⟩
  have ay := an_sum_axis w ax (ad_axis w rr) xr
  obtain ⟨z,_,yz,_⟩ := am_star_total w ay
  obtain ⟨p,tr⟩ := (an_group w).reversible.toProbeSum.total y z
  obtain ⟨d,hd,dd⟩ := branch_positive_root w ((branch_balance w ax xx hr rr xr yz tr).2.2 ny)
  obtain ⟨a,ay'⟩ := ap_divide w (ad_axis w dd) ay hd.2
  exact ⟨a,b,r,y,xx,hr,rr,xr,.inr ⟨ny,z,p,d,yz,tr,hd,dd,ay'⟩⟩

/-- Both outputs square to the original input. If the output is fixed,
    it has a diagonal contact. The vanishing case cannot recur. -/
theorem branch_normalized_square (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e n o) (ii : am_mul Q e o i i n)
    (ax : Aligned Q e x) (live : ¬ SameRow Q x o)
    (out : (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
      IntrinsicSum Q x r y ∧
      ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
       (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
         ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y)))) :
    am_mul Q e o a a x ∧ (am_star Q e o a a → ro_real_square Q e o a) := by
  obtain ⟨b,r,y,xx,hr,rr,xr,side⟩ := out
  have reg := branch_regular w live xx hr rr xr
  rcases side with ⟨yo,s,_,ss,ia⟩|⟨ny,z,p,d,yz,tr,hd,dd,ad⟩
  · obtain ⟨v,rx⟩ := (an_group w).reversible.toProbeSum.total r x
    have ro := (ag_rows w am_refl am_refl (am_trans ((an_group w).comm rx xr) yo)).mp rx
    have aa := rr_square_product w ii ss ia ((an_left w en).mpr ro)
    exact ⟨aa,fun h => (reg.mpr (fun _ => ⟨a,h,aa⟩) yo).elim⟩
  obtain ⟨⟨q,yy,xp⟩,_,hp⟩ := branch_balance w ax xx hr rr xr yz tr
  have ap := am_star_axis w (ro_self w (hp ny).1)
  obtain ⟨c,ac,_⟩ := am_total w (ad_axis w ad) a
  obtain ⟨t,tp,_⟩ := am_total w (am_closed w ac (ad_axis w ad)) p
  have tt := rr_square_product w ac dd ad tp
  have tq := am_congr w tt yy am_refl am_refl
  have cx := (am_cancel w (hp ny).2 (aq_comm w tp ap) (aq_comm w xp ap)).mpr tq
  have aa := am_move w ac am_refl am_refl cx
  refine ⟨aa,?_⟩
  intro ha
  exact ro_quot w hd.1 (ro_add w ⟨a,ha,aa⟩ hr.1 xr) hd.2 ad

#print axioms branch_regular
#print axioms branch_normalize
#print axioms branch_normalized_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
