import ThermalScalarTest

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

/-- The mode diagonal lies below the recovered count 3a.
    Indeed the exact positive count a−2b has a predecessor, so
    x(a−2b)=a gives x≤a, and N+2W=3x. -/
theorem thermal_count_ceiling (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a)
    (atb : am_mul Q e o a T b) (geo : ModeGeometry Q e o K L r s T x W p q A G N)
    (rw : am_mul Q e o r W j) (nj : IntrinsicSum Q N j i) (sx : am_mul Q e o s x i) :
    ∃ m, am_mul Q e o s a m ∧ rc_count Q e o m ∧ ro_less Q e o N m := by
  obtain ⟨_,_,_,_,_,px,pw,_,_,u,_,_,t,_,rt,_,_,ut,xt,_⟩ := thermal_geometry_read w geo
  have au := raq_cross w rt atb (thermal_twice w two bd)
  have ae := am_one_right w (ad_axis w atb)
  obtain ⟨l,alt,_⟩ := am_total w (ad_axis w atb) t
  have dl := ag_distrib w ut au alt ae
  have xl := raq_cross w alt xt ae
  obtain ⟨g,cg,ng,dg⟩ := (roc_gap w (count_add w cb cb bd) ca).mp low
  have gl := (an_group w).cancel dg dl am_refl
  obtain ⟨h,ch,he⟩ := (rc_cases cg).resolve_left ng
  have eh := an_swap w ((ag_rows w am_refl am_refl gl).mp he)
  obtain ⟨m,sa,_⟩ := am_total w (ad_axis w sx) a
  have im := am_compose w sx xl sa
  obtain ⟨v,ih,_⟩ := am_total w (ad_axis w im) h
  have iv := ag_distrib w eh (am_one_right w (ad_axis w im)) ih im
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pj := ro_times w pr pw rw
  have nv := ro_product w (ro_times w ps px sx).1 (roc_nonnegative w ch) ih
  obtain ⟨z,jv⟩ := (an_group w).reversible.toProbeSum.total j v
  exact ⟨m,sa,count_mul w (rc_succ (rc_succ (count_one w) two) three) ca sa,
    z,ro_rise w nv pj (an_swap w jv),az_rotate w nj jv iv⟩

/-- Both addends in the proposed entropy come from the same
    two measured modes. The upper count exists for every such pair. -/
theorem thermal_log_modes (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (five : IntrinsicSum Q r s k)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (nb : ¬ SameRow Q b o)
    (bd : IntrinsicSum Q b b d) (low : ro_less Q e o d a) :
    ∃ T x W p q A G N c, am_mul Q e o a T b ∧
      ModeGeometry Q e o K L r s T x W p q A G N ∧ ro_positive Q e o A ∧
      (∃ y, hs_pair Q e o true e y e y N) ∧
      am_mul Q e o s a c ∧ rc_count Q e o c ∧ ro_less Q e o N c ∧
      ∀ m, rc_count Q e o m →
        (∃ l u d v, RadialBand Q e o N l u ∧ IntrinsicSum Q l d u ∧
          am_mul Q e o m d v ∧ ro_less Q e o v e) ∧
        (∃ l u d v, EntropyBand Q e o A N l u ∧ IntrinsicSum Q l d u ∧
          am_mul Q e o m d v ∧ ro_less Q e o v e) ∧
        ∀ x y d v, IntrinsicSum Q x d y → am_mul Q e o m d v →
          (∀ l u, EntropyBand Q e o A N l u → RadialLe Q e o l x) →
          (∀ l u, EntropyBand Q e o A N l u → RadialLe Q e o y u) → ro_less Q e o v e := by
  obtain ⟨T,_,_,_,x,W,p,q,A,G,_,N,_,_,_,_,_,_,atb,_,_,_,geo,_,_,_,_,_,_,_,_,_,pA,
    _,_,_,_,_,rw,nj,sx,form,_⟩ := thermal_mode_record w k' l' two three five ca cb nb bd low
  obtain ⟨c,sa,cc,small⟩ := thermal_count_ceiling w two three ca cb bd low atb geo rw nj sx
  refine ⟨T,x,W,p,q,A,G,N,c,atb,geo,pA,form,sa,cc,small,?_⟩
  intro m cm
  have prec := thermal_entropy_precision w k' l' form cc small cm A
  exact ⟨thermal_precision w k' l' form cc small cm,prec,
    fun _ _ _ _ xd md xx yy => thermal_close w cm xd md xx yy prec⟩

#print axioms thermal_count_ceiling
#print axioms thermal_log_modes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
