import ThermalMatch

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

/-- On the origin row a positive power is still on the origin row. -/
theorem thermal_null_power (w : rw_marked Q e o f M D P)
    (jb : rpow_at Q e o j b E) (nb : ¬ SameRow Q b o) (jo : SameRow Q j o) :
    SameRow Q E o := by
  rcases rpow_cases jb with z|⟨_,_,_,_,ju⟩
  · exact False.elim (nb z.1)
  exact (am_zero w ju).mpr (.inl jo)

/-- Match the compact metric, the first response, and the amplitude
    against the other face's curvature at the same diagonal. All
    counts and all powers are constructed in the recovered rows. -/
theorem thermal_local (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    ∃ d q t m j, K x x d ∧ hs_read Q e o true e x e o q t ∧
      PlaneDet Q e o f (ChartMetric Q e o true x x) m ∧
      PlaneDet Q e o f (FirstResponse Q e o true x x) m ∧
      ResponseShell Q e o L d j ∧ am_mul Q e o m j q ∧
      (SameRow Q j o ↔ SameRow Q x o) ∧ (∃ p, Amplitude Q e o K x o p) ∧
      ∀ p, Amplitude Q e o K x o p → am_mul Q e o p p m ∧
      ∀ a b, rc_count Q e o a → rc_count Q e o b → ¬ SameRow Q b o →
      ∃ n u v E C H, IntrinsicSum Q b b n ∧ rpow_at Q e o p a u ∧ rpow_at Q e o m b v ∧
        rpow_at Q e o j b E ∧ rpow_at Q e o q b C ∧ am_mul Q e o E u H ∧
        (SameRow Q x o → SameRow Q H o ∧ SameRow Q C o) ∧
        (¬ SameRow Q x o →
          ((SameRow Q u v ↔ SameRow Q a n) ∧ (ro_less Q e o u v ↔ ro_less Q e o n a) ∧
            (ro_less Q e o v u ↔ ro_less Q e o a n)) ∧
          (SameRow Q H C ↔ SameRow Q a n) ∧ (ro_less Q e o H C ↔ ro_less Q e o n a) ∧
            (ro_less Q e o C H ↔ ro_less Q e o a n)) := by
  obtain ⟨d,kd,pd⟩ := (compact_entries w k').2.2 x
  obtain ⟨_,_,_,q,t,m,j,_,_,_,_,_,_,read,_,_,_,metric,response,_,dm,_,_,_,_,_,_,_,_,mj,nj,_,
    zero,_,_,⟨_,_,_,_,curve⟩,_⟩ := thermal_reading w k' l' kd
  obtain ⟨existsP,all⟩ := thermal_amplitude w k' kd
  refine ⟨d,q,t,m,j,kd,read,metric,response,(curve j).mpr am_refl,mj,zero,existsP,?_⟩
  intro p amp
  obtain ⟨pp,g,pg,gd⟩ := all p amp
  have gm := (am_cancel w pd.2 (am_reverse w gd) dm).mpr am_refl
  have sq := am_move w pg am_refl am_refl gm
  refine ⟨sq,?_⟩
  intro a b ca cb nb
  have rj := am_star_axis w (ro_self w nj)
  obtain ⟨n,bb⟩ := (an_group w).reversible.toProbeSum.total b b
  obtain ⟨u,_,pa,_⟩ := rpow_total w (ad_axis w sq) ca
  obtain ⟨v,_,mb,_⟩ := rpow_total w (ad_axis w mj) cb
  obtain ⟨E,re,jb,_⟩ := rpow_total w rj cb
  obtain ⟨C,_,qb,_⟩ := rpow_total w (am_closed w mj rj) cb
  obtain ⟨H,eu,_⟩ := am_total w re u
  refine ⟨n,u,v,E,C,H,bb,pa,mb,jb,qb,eu,?_,?_⟩
  · intro xo
    have eo := thermal_null_power w jb nb (zero.mpr xo)
    exact ⟨(am_zero w eu).mpr (.inl eo),(am_zero w ((rpow_product w mj mb jb).mp qb)).mpr (.inr eo)⟩
  intro nx
  have ed := thermal_above w k' nx kd
  have me := (ro_dilate w pd dm (am_one_right w (ad_axis w dm))).mpr ed
  have pe := (thermal_square_lt w pp sq).mpr me
  have pj : ro_positive Q e o j := ⟨nj,fun jo => nx (zero.mp jo)⟩
  exact ⟨thermal_metric_compare w pp pe sq bb pa mb,
    thermal_curvature_compare w pp pe sq pj mj bb pa mb jb qb eu⟩

#print axioms thermal_null_power
#print axioms thermal_local
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
