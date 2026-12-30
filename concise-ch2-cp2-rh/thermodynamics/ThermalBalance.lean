import ThermalFactors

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

/-- Stationary sum equation for the second column of the measured
    triangular product. The per-step input is the measured width q. -/
def StepBalance (Q : X → X → Prop) (e o q R S V B Z : X) : Prop :=
  (∃ s, am_mul Q e o S B s ∧ IntrinsicSum Q s q B) ∧
    ∃ r v, am_mul Q e o R Z r ∧ am_mul Q e o V B v ∧ IntrinsicSum Q r v Z

/-- Rewrite x y + p = y as (1-x) y = p. -/
theorem thermal_difference (w : rw_marked Q e o f M D P)
    (rx : Aligned Q e x) (xd : IntrinsicSum Q x d e) :
    (∃ u, am_mul Q e o x y u ∧ IntrinsicSum Q u p y) ↔ am_mul Q e o d y p := by
  constructor
  · rintro ⟨u,xu,up⟩
    obtain ⟨v,dv,_⟩ := am_total w (az_diff_axis w rx am_unit xd) y
    have uv := ad_right w (an_group w) xd xu dv am_one_left
    exact am_move w dv am_refl am_refl ((an_group w).cancel uv up am_refl)
  intro dp
  obtain ⟨u,xu,_⟩ := am_total w rx y
  exact ⟨u,xu,ad_right w (an_group w) xd xu dp am_one_left⟩

/-- With a positive input, a positive stationary value is possible
    only under strict contraction. -/
theorem thermal_contracts (w : rw_marked Q e o f M D P)
    (py : ro_positive Q e o y) (pp : ro_positive Q e o p)
    (xy : am_mul Q e o x y u) (up : IntrinsicSum Q u p y) : ro_less Q e o x e := by
  have ry := am_star_axis w (ro_self w py.1)
  exact (ro_dilate w py (aq_comm w xy ry) (am_one_right w ry)).mpr ⟨p,pp,up⟩

/-- Positive division for the recovered order, with row uniqueness. -/
theorem thermal_divide (w : rw_marked Q e o f M D P)
    (pd : ro_positive Q e o d) (pp : ro_positive Q e o p) :
    ∃ y, ro_positive Q e o y ∧ am_mul Q e o d y p ∧
      ∀ z, am_mul Q e o d z p ↔ SameRow Q z y := by
  have rd := am_star_axis w (ro_self w pd.1)
  obtain ⟨y,yd⟩ := ap_divide w rd (am_star_axis w (ro_self w pp.1)) pd.2
  have dy := aq_comm w yd rd
  have py : ro_positive Q e o y :=
    ⟨ro_quot w pd.1 pp.1 pd.2 yd,fun z => pp.2 ((am_zero w yd).mpr (.inl z))⟩
  exact ⟨y,py,dy,fun _ => ⟨fun dz => (am_cancel w pd.2 dz dy).mpr am_refl,
    fun zy => am_move w dy am_refl (am_rev zy) am_refl⟩⟩

/-- A positive solution, when present, is determined even among
    candidates whose sign has not been specified. -/
theorem thermal_resolvent (w : rw_marked Q e o f M D P)
    (pq : ro_positive Q e o q) (ps : ro_positive Q e o S) (pv : ro_positive Q e o V)
    (sv : IntrinsicSum Q S V R) :
    (ro_less Q e o R e ↔
      ∃ B Z, ro_positive Q e o B ∧ ro_positive Q e o Z ∧ StepBalance Q e o q R S V B Z) ∧
    ∀ B Z, ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
      (∀ b z, StepBalance Q e o q R S V b z ↔ SameRow Q b B ∧ SameRow Q z Z) ∧
      ∃ r s g m, IntrinsicSum Q R r e ∧ IntrinsicSum Q S s e ∧
        ro_positive Q e o r ∧ ro_positive Q e o s ∧
        am_mul Q e o r s g ∧ am_mul Q e o g Z m ∧ am_mul Q e o V q m := by
  have pr := ro_rise w ps.1 pv sv
  have rr := am_star_axis w (ro_self w pr.1)
  have rs := am_star_axis w (ro_self w ps.1)
  have rv := am_star_axis w (ro_self w pv.1)
  have sr : ro_less Q e o S R := ⟨V,pv,sv⟩
  constructor
  · constructor
    · intro re
      obtain ⟨s,ps',ss⟩ := ro_trans w sr re
      obtain ⟨r,pr',rr'⟩ := re
      obtain ⟨B,pb,sb,_⟩ := thermal_divide w ps' pq
      obtain ⟨v,vb,_⟩ := am_total w rv B
      obtain ⟨Z,pz,rz,_⟩ := thermal_divide w pr' (ro_times w pv pb vb)
      obtain ⟨u,ru,uv⟩ := (thermal_difference w rr rr').mpr rz
      exact ⟨B,Z,pb,pz,(thermal_difference w rs ss).mpr sb,u,v,ru,vb,uv⟩
    rintro ⟨B,Z,pb,pz,_,u,v,ru,vb,uv⟩
    exact thermal_contracts w pz (ro_times w pv pb vb) ru uv
  rintro B Z pb pz ⟨fst,u,v,ru,vb,uv⟩
  have re := thermal_contracts w pz (ro_times w pv pb vb) ru uv
  obtain ⟨s,ps',ss⟩ := ro_trans w sr re
  obtain ⟨r,pr',rr'⟩ := re
  have sb := (thermal_difference w rs ss).mp fst
  have rz := (thermal_difference w rr rr').mp ⟨u,ru,uv⟩
  constructor
  · intro b z
    constructor
    · rintro ⟨first,l,m,rl,bm,lm⟩
      have bB := (am_cancel w ps'.2 ((thermal_difference w rs ss).mp first) sb).mpr am_refl
      have zm := (thermal_difference w rr rr').mp ⟨l,rl,lm⟩
      exact ⟨bB,(am_cancel w pr'.2 zm rz).mpr (am_congr w bm vb am_refl bB)⟩
    rintro ⟨bB,zZ⟩
    exact ⟨(thermal_difference w rs ss).mpr (am_move w sb am_refl (am_rev bB) am_refl),
      u,v,am_move w ru am_refl (am_rev zZ) am_refl,am_move w vb am_refl (am_rev bB) am_refl,
      (ag_rows w am_refl am_refl (am_rev zZ)).mp uv⟩
  obtain ⟨g,sg,_⟩ := am_total w (ad_axis w sb) r
  obtain ⟨m,sm,_⟩ := am_total w (ad_axis w sb) v
  obtain ⟨l,sl,_⟩ := am_total w (ad_axis w sb) V
  exact ⟨r,s,g,m,rr',ss,pr',ps',aq_comm w sg (ad_axis w rz),am_compose w sg rz sm,
    az_exchange w sl (aq_comm w sl rv) vb sb sm⟩

/-- Every non-origin point gives an actual step. Each such step has
    a unique positive balance exactly throughout the decay range. -/
theorem thermal_mesh (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∀ a b, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q a o → ¬ SameRow Q b o →
    ∀ x, ¬ SameRow Q x o →
      (∃ y q R S V, WeightedStep Q e o K L a b x y q R S V) ∧
      ∀ y q R S V, WeightedStep Q e o K L a b x y q R S V →
        (ro_positive Q e o q ∧ ro_positive Q e o S ∧ ro_positive Q e o V ∧
         IntrinsicSum Q S V R ∧ am_mul Q e o R q V ∧
         (ro_less Q e o R e ↔ AmplitudeDecay Q e o K L a b) ∧
         ∃ E J u W A B, K y y E ∧ ResponseShell Q e o L E J ∧ Amplitude Q e o K y o u ∧
           rpow_at Q e o V b W ∧ rpow_at Q e o J b A ∧ rpow_at Q e o u a B ∧ am_mul Q e o A B W) ∧
        (AmplitudeDecay Q e o K L a b ↔
          ∃ B Z, ro_positive Q e o B ∧ ro_positive Q e o Z ∧ StepBalance Q e o q R S V B Z) ∧
        ∀ B Z, ro_positive Q e o B → ro_positive Q e o Z → StepBalance Q e o q R S V B Z →
          (∀ b' z, StepBalance Q e o q R S V b' z ↔ SameRow Q b' B ∧ SameRow Q z Z) ∧
          ∃ r s g m, IntrinsicSum Q R r e ∧ IntrinsicSum Q S s e ∧
            ro_positive Q e o r ∧ ro_positive Q e o s ∧
            am_mul Q e o r s g ∧ am_mul Q e o g Z m ∧ am_mul Q e o V q m := by
  intro a b ca cb na nb x nx
  refine ⟨thermal_step_exists w k' l' ca cb x,?_⟩
  intro y q R S V step
  have facts := thermal_factors w k' l' na nb nx step
  refine ⟨facts,?_⟩
  obtain ⟨pq,ps,pv,sv,_,test,_⟩ := facts
  obtain ⟨ok,unique⟩ := thermal_resolvent w pq ps pv sv
  exact ⟨test.symm.trans ok,unique⟩

#print axioms StepBalance
#print axioms thermal_difference
#print axioms thermal_contracts
#print axioms thermal_divide
#print axioms thermal_resolvent
#print axioms thermal_mesh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
