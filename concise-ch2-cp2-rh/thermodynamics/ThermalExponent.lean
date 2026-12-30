import ThermalEstimates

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

/-- Cancel the b-fold diagonal against twice the corresponding
    amplitude exponent. The weighted diagonal is P^(a-2b). -/
theorem thermal_factor_power (w : rw_marked Q e o f M D P)
    (pp : am_mul Q e o p p j) (jd : am_mul Q e o j d e)
    (bb : IntrinsicSum Q b b n) (ng : IntrinsicSum Q n g a) (cg : rc_count Q e o g)
    (db : rpow_at Q e o d b E) (pa : rpow_at Q e o p a v)
    (ve : am_mul Q e o v E R) : rpow_at Q e o p g R := by
  have cb := rpow_count db
  obtain ⟨l,rl,pl,_⟩ := rpow_total w pa.1 cb
  obtain ⟨t,ll,_⟩ := am_total w rl l
  have jb := (rpow_product w pp pl pl).mpr ll
  have te := (rpow_product w jd jb db).mp (rpow_unit w cb)
  obtain ⟨u,ru,pg,_⟩ := rpow_total w pa.1 cg
  have ut := (rpow_add_iff w pg (rpow_add w pl pl bb ll) (an_swap w ng)).mp pa
  exact rpow_move w pg am_refl am_refl (am_rev (am_assoc w ut te ve (am_one_right w ru)))

/-- The only factor needed in the error estimates is itself a
    positive count power of the original compact diagonal D. -/
theorem thermal_inverse_power (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (step : WeightedStep Q e o K L a b x y q R S V)
    (ok : AmplitudeDecay Q e o K L a b) :
    ∃ n g d p F c, IntrinsicSum Q b b n ∧ IntrinsicSum Q n g a ∧
      ¬ SameRow Q g o ∧ K x x d ∧ Amplitude Q e o K x o p ∧
      rpow_at Q e o p g R ∧ rpow_at Q e o d g F ∧ am_mul Q e o R R c ∧ am_mul Q e o c F e := by
  obtain ⟨h,t,d,C,J,H,T,E,_,_,p,_,v,rx,_,px,_,_,_,_,db,_,_,pa,ve,_⟩ := step
  have kd := rx.2.2.1
  have ca := rpow_count pa
  have cb := rpow_count db
  obtain ⟨_,_,n,_,_,_,_,bb,test,_⟩ := thermal_temperature w k' l' ca cb na nb
  obtain ⟨g,cg,ng,plus⟩ := (roc_gap w (count_add w cb cb bb) ca).mp (test.mp ok)
  obtain ⟨_,j,pp,jd⟩ := (thermal_amplitude w k' kd).2 p px
  have pg := thermal_factor_power w pp jd bb plus cg db pa ve
  obtain ⟨F,_,dg,_⟩ := rpow_total w db.1 cg
  obtain ⟨c,rr,_⟩ := am_total w (rpow_axis w pg) R
  have jg := (rpow_product w pp pg pg).mpr rr
  exact ⟨n,g,d,p,F,c,bb,plus,ng,kd,px,pg,dg,rr,(rpow_product w jd jg dg).mp (rpow_unit w cg)⟩

/-- Passing to any positive count power preserves exactly which
    gains can be exceeded, even when counts are bounded in the field. -/
theorem thermal_power_cover (w : rw_marked Q e o f M D P)
    (ed : ro_less Q e o e d) (dg : rpow_at Q e o d g F) (ng : ¬ SameRow Q g o) :
    (∃ k h, rpow_at Q e o F k h ∧ ro_less Q e o m h) ↔
    ∃ k h, rpow_at Q e o d k h ∧ ro_less Q e o m h := by
  have cg := rpow_count dg
  have rg := am_star_axis w (rc_self w cg)
  constructor
  · rintro ⟨k,h,fk,mh⟩
    obtain ⟨i,gk,_⟩ := am_total w rg k
    exact ⟨i,h,thermal_iterate w dg fk gk,mh⟩
  rintro ⟨k,h,dk,mh⟩
  have ck := rpow_count dk
  obtain ⟨j,cj,je⟩ := (rc_cases cg).resolve_left ng
  obtain ⟨l,jk,_⟩ := am_total w (am_star_axis w (rc_self w cj)) k
  obtain ⟨i,gk,_⟩ := am_total w rg k
  have lk := ad_right w (an_group w) je jk am_one_left gk
  obtain ⟨u,_,fk,_⟩ := rpow_total w (rpow_axis w dg) ck
  have di := thermal_iterate w dg fk gk
  refine ⟨k,u,fk,?_⟩
  rcases ro_cases w l with lo|nl
  · exact ro_lt_rows w mh am_refl (rpow_congr w dk di am_refl ((rc_add_zero w lo).mp (an_swap w lk)))
  exact ro_trans w mh (rpow_increasing w ed dk di
    ⟨l,⟨roc_nonnegative w (count_mul w cj ck jk),nl⟩,an_swap w lk⟩)

#print axioms thermal_factor_power
#print axioms thermal_inverse_power
#print axioms thermal_power_cover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
