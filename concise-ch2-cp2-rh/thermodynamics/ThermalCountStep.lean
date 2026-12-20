import ThermalRawEndpoints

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

/-- The product of the two denominators resolves the difference
    of any distinct ordered count ratios. This uses discreteness
    of the recovered counts only. -/
theorem thermal_count_step (w : rw_marked Q e o f M D P)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (cx : rc_count Q e o x)
    (cy : rc_count Q e o y) (nb : ¬ SameRow Q b o) (ny : ¬ SameRow Q y o)
    (atb : am_mul Q e o a T b) (xsy : am_mul Q e o x S y)
    (sh : IntrinsicSum Q S h T) (ph : ro_positive Q e o h) :
    ∃ m v, am_mul Q e o a x m ∧ rc_count Q e o m ∧ ro_positive Q e o m ∧
      am_mul Q e o m h v ∧ RadialLe Q e o e v := by
  have pa : ro_positive Q e o a :=
    ⟨roc_nonnegative w ca,fun z => nb ((am_zero w atb).mpr (.inl z))⟩
  have px : ro_positive Q e o x :=
    ⟨roc_nonnegative w cx,fun z => ny ((am_zero w xsy).mpr (.inl z))⟩
  obtain ⟨m,ax,_⟩ := am_total w (ad_axis w atb) x
  have pm := ro_times w pa px ax
  obtain ⟨l,ay,_⟩ := am_total w (ad_axis w atb) y
  obtain ⟨u,xb,_⟩ := am_total w (ad_axis w xsy) b
  obtain ⟨v,mh,_⟩ := am_total w (am_star_axis w (ro_self w pm.1)) h
  have ms := am_compose w ax xsy ay
  have mt := am_compose w (aq_comm w ax (ad_axis w xsy)) atb xb
  have lu := ag_distrib w sh ms mh mt
  have lt : ro_less Q e o l u := ⟨v,ro_times w pm ph mh,lu⟩
  obtain ⟨g,cg,ng,lg⟩ := (roc_gap w (count_mul w ca cy ay) (count_mul w cx cb xb)).mp lt
  obtain ⟨d,cd,de⟩ := (rc_cases cg).resolve_left ng
  have gv := (an_group w).cancel lg lu am_refl
  exact ⟨m,v,ax,count_mul w ca cx ax,pm,mh,
    d,roc_nonnegative w cd,an_swap w ((ag_rows w am_refl am_refl gv).mp de)⟩

/-- On a positive mode the first radius alone exceeds S.
    Scale the cold endpoint by S to compare the quotient
    quadrance sum a with the actual parameter step h. -/
theorem thermal_step_visible (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (next : ModeGeometry Q e o K L r s S y z i j B H R)
    (ps : ro_positive Q e o S) (ph : ro_positive Q e o h)
    (sa : am_mul Q e o S a l) (hb : am_mul Q e o h B l) : ro_less Q e o h a := by
  obtain ⟨ei,_,ij,_,_,py,_,_,_,v,_,_,_,_,rs,_,_,_,_,yv,_⟩ := thermal_geometry_read w next
  have ss := ad_right w (an_group w) two am_one_left am_one_left rs
  have pv := ro_rise w ps.1 ps ss
  have pi := ro_times w py pv yv
  obtain ⟨m,iv,_⟩ := am_total w (am_star_axis w (ro_self w pi.1)) v
  have vm := ad_right w (an_group w) ei am_one_left iv yv
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,zj,_⟩ := next
  have vs : ro_less Q e o S i := ro_trans w ⟨S,ps,ss⟩ ⟨m,ro_times w pi pv iv,vm⟩
  obtain ⟨d,pd,sd⟩ := vs
  obtain ⟨k,dj⟩ := (an_group w).reversible.toProbeSum.total d j
  have sb : ro_less Q e o S B :=
    ⟨k,ro_rise w (ro_diag w zj) pd (an_swap w dj),az_rotate w sd dj ij⟩
  obtain ⟨q,hs,_⟩ := am_total w (ad_axis w hb) S
  exact (ro_dilate w ps (aq_comm w hs (ad_axis w sa)) sa).mpr ((ro_dilate w ph hs hb).mp sb)

#print axioms thermal_count_step
#print axioms thermal_step_visible
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
