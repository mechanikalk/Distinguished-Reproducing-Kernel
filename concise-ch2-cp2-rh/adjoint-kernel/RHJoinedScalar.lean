import RHJoinedRows

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Gain 6 N(H) (1+N(J)) from the four actual readings. Both
    operators and the self-adjoint gain exist at every scalar. -/
theorem joined_scalar (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e t) (three : IntrinsicSum Q t e n) (six : IntrinsicSum Q n n h)
    (rx : Aligned Q e x) :
    ∃ a y H J W m p b q r, am_star Q e o x a ∧ IntrinsicSum Q a y e ∧
    IntrinsicSum Q y H x ∧ IntrinsicSum Q a J x ∧ IntrinsicSum Q e J W ∧
    am_star Q e o H H ∧ (∃ j, am_star Q e o J j ∧ IntrinsicSum Q J j o) ∧
    (∀ x y u v a, am_mul Q e o H x y → am_mul Q e o H u v →
      (ap_value Q e o y u a ↔ ap_value Q e o x v a)) ∧
    (∀ x y u v t a, am_mul Q e o J x y → am_mul Q e o J u v → IntrinsicSum Q v t o →
      (ap_value Q e o y u a ↔ ap_value Q e o x t a)) ∧
    NormAt Q e o H m ∧ NormAt Q e o J p ∧ IntrinsicSum Q e p b ∧ NormAt Q e o W b ∧
    am_mul Q e o m b q ∧ am_mul Q e o h q r ∧ ro_real_square Q e o r ∧ am_star Q e o r r ∧
    (SameRow Q r o ↔ Critical Q e o x) ∧
    (∀ a b c g, EvenCell Q e o K L x x a → EvenCell Q e o K L y y b →
        EvenCell Q e o K L x y c → EvenCell Q e o K L y x g →
        ∃ i j, IntrinsicSum Q a b i ∧ IntrinsicSum Q g c j ∧ IntrinsicSum Q j r i ∧
          (SameRow Q j i ↔ Critical Q e o x)) ∧
    ((∀ u v, EvenCell Q e o K L x u v ↔ EvenCell Q e o K L y u v) ↔ Critical Q e o x) := by
  have group := an_group w
  obtain ⟨a,ra,xa,_⟩ := am_star_total w rx
  obtain ⟨y,ay⟩ := group.reversible.onto a e
  have ry := az_diff_axis w ra am_unit ay
  obtain ⟨H,yh⟩ := group.reversible.onto y x
  obtain ⟨J,aj⟩ := group.reversible.onto a x
  obtain ⟨W,xy⟩ := group.reversible.toProbeSum.total x y
  obtain ⟨sh,sj,ej,line⟩ := joined_parts w xa ay yh aj xy
  obtain ⟨opH,opJ⟩ := joint_operators w sh sj
  obtain ⟨p,b,np,nb,ep,pb,nw⟩ := joined_skew_norm w sj ej
  obtain ⟨m,nm⟩ := scalar_norm w (am_star_axis w sh)
  obtain ⟨u,xx,_⟩ := am_total w rx x
  obtain ⟨v,yy,_⟩ := am_total w ry y
  obtain ⟨d,vd⟩ := group.reversible.onto v u
  have hw := powers_difference w xx yy yh xy vd
  obtain ⟨q,dn⟩ := scalar_norm w (am_closed w hw (an_sum_axis w rx ry xy))
  have mb := norm_mul w nm nb hw dn
  have pt := ro_rise w (ro_unit w).1 (ro_unit w) two
  have pn := ro_rise w pt.1 (ro_unit w) three
  have ph := ro_rise w pn.1 pn six
  obtain ⟨r,hq,_⟩ := am_total w (am_star_axis w (ro_self w ph.1)) q
  have pr := ro_product w ph.1 (ro_diag w (norm_pair_axis w dn)) hq
  have crit : SameRow Q r o ↔ Critical Q e o x := by
    have cancel := am_cancel w ph.2 hq (am_zero_right w (ad_axis w hq))
    have eq := am_cancel w pb.2 (aq_comm w mb (am_star_axis w (ro_self w pb.1)))
      (am_zero_right w (am_star_axis w (ro_self w pb.1)))
    exact cancel.symm.trans (eq.symm.trans ((norm_zero w nm).trans line))
  exact ⟨a,y,H,J,W,m,p,b,q,r,xa,ay,yh,aj,ej,sh,sj,opH,opJ,nm,np,ep,nb,mb,hq,pr,
    ro_self w pr,crit,joined_exact w kval lval two three six xx yy vd dn hw nw yh line hq⟩

#print axioms joined_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
