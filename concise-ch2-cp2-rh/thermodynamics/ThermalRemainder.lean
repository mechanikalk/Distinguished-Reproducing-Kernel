import ThermalSum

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

/-- The second entry of the upper row of the n-th power is W.
    Applying that row to the balance column gives H. -/
def ShellGap (Q : X → X → Prop) (e o R S B Z n H : X) : Prop :=
  ∃ r s W z u, rpow_at Q e o R n r ∧ rpow_at Q e o S n s ∧
    IntrinsicSum Q s W r ∧ am_mul Q e o r Z z ∧ am_mul Q e o W B u ∧
    IntrinsicSum Q z u H

theorem thermal_gap_unique (w : rw_marked Q e o f M D P)
    (h₁ : ShellGap Q e o R S B Z n H) (h₂ : ShellGap Q e o R S B Z n G) :
    SameRow Q H G := by
  obtain ⟨r,s,i,z,u,rn,sn,si,rz,ib,zu⟩ := h₁
  obtain ⟨p,t,j,a,v,pn,tn,tj,pa,jb,av⟩ := h₂
  have rp := rpow_unique w rn pn
  have tj' := (ag_rows w (rpow_unique w tn sn) am_refl (am_rev rp)).mp tj
  have ij := (an_group w).cancel si tj' am_refl
  have av' := (ag_rows w (am_congr w rz pa rp am_refl) (am_congr w ib jb ij am_refl) am_refl).mp zu
  exact (an_group w).single av' av

/-- Expand one step against the balance column. All products are
    evaluated on rows. The width times W is precisely the decrease. -/
theorem thermal_gap_step (w : rw_marked Q e o f M D P)
    (sv : IntrinsicSum Q S V R) (bal : StepBalance Q e o q R S V B Z)
    (gap : ShellGap Q e o R S B Z n H) (nk : IntrinsicSum Q n e k)
    (rn : rpow_at Q e o R n r) (sn : rpow_at Q e o S n s) (sw : IntrinsicSum Q s W r)
    (qp : am_mul Q e o q W p) :
    ∃ G, ShellGap Q e o R S B Z k G ∧ IntrinsicSum Q p G H := by
  obtain ⟨⟨i,si,iq⟩,j,v,rj,vb,jv⟩ := bal
  have rr := rpow_axis w rn
  have rs := rpow_axis w sn
  have rw' := az_diff_axis w rs rr sw
  obtain ⟨z,rz,_⟩ := am_total w rr Z
  obtain ⟨u,wu,_⟩ := am_total w rw' B
  obtain ⟨h,zu⟩ := (an_group w).reversible.toProbeSum.total z u
  have hH := thermal_gap_unique w ⟨r,s,W,z,u,rn,sn,sw,rz,wu,zu⟩ gap
  obtain ⟨a,ra,_⟩ := am_total w rr R
  obtain ⟨b,sb,_⟩ := am_total w rs S
  obtain ⟨l,bl⟩ := (an_group w).reversible.onto b a
  obtain ⟨x,y,rx,sy,xy⟩ := thermal_cross w sw sv sn.1 rr sb ra bl
  obtain ⟨c,rc,_⟩ := am_total w rr j
  obtain ⟨d,rd,_⟩ := am_total w rr v
  obtain ⟨g,wg,_⟩ := am_total w rw' i
  have ac := am_compose w ra rj rc
  have xd := am_compose w rx vb rd
  have yg := am_compose w (aq_comm w sy rw') si wg
  have cd := ag_distrib w jv rc rd rz
  have gp := ag_distrib w iq wg (aq_comm w qp rw') wu
  obtain ⟨m,dg⟩ := (an_group w).reversible.toProbeSum.total d g
  obtain ⟨L,lm,_⟩ := am_total w (az_diff_axis w (am_closed w sb sn.1) (am_closed w ra rn.1) bl) B
  have ml := (an_group w).single dg (ad_right w (an_group w) xy xd yg lm)
  have lb := am_move w lm am_refl am_refl (am_rev ml)
  obtain ⟨G,zg⟩ := (an_group w).reversible.toProbeSum.total z g
  have cm := az_rotate w cd dg zg
  have ph := az_rotate w (an_swap w gp) (an_swap w zg) (an_swap w zu)
  exact ⟨G,⟨a,b,l,c,m,rpow_succ rn nk (aq_comm w ra rn.1),rpow_succ sn nk (aq_comm w sb sn.1),
    bl,ac,lb,cm⟩,(ag_rows w am_refl am_refl hH).mp ph⟩

/-- The finite sum and the remainder add up to the balance value at
    every index, including exponent zero. -/
theorem thermal_telescopes (w : rw_marked Q e o f M D P)
    (rr : Aligned Q e R) (rs : Aligned Q e S)
    (sv : IntrinsicSum Q S V R) (bal : StepBalance Q e o q R S V B Z)
    (sum : ShellSum Q e o q R S n A) :
    ∃ H, ShellGap Q e o R S B Z n H ∧ IntrinsicSum Q A H Z := by
  refine sum (fun n A => ∃ H, ShellGap Q e o R S B Z n H ∧ IntrinsicSum Q A H Z) ?_ ?_
  · intro n A no ao
    have z : IntrinsicSum Q Z o Z := (rc_add_zero w am_refl).mpr am_refl
    have ee : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
    exact ⟨Z,⟨e,e,o,Z,o,rpow_null rr no am_refl,rpow_null rs no am_refl,ee,
      am_one_left,am_zero_left,z⟩,an_swap w ((rc_add_zero w ao).mpr am_refl)⟩
  rintro n k u v r s W p ⟨H,gap,uh⟩ nk rn sn sw qp up
  obtain ⟨G,g,pg⟩ := thermal_gap_step w sv bal gap nk rn sn sw qp
  exact ⟨G,g,an_swap w (az_rotate w (an_swap w pg) (an_swap w up) (an_swap w uh))⟩

#print axioms ShellGap
#print axioms thermal_gap_unique
#print axioms thermal_gap_step
#print axioms thermal_telescopes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
