import ParticleMetricLaws
import ParticleMetricNumbers
import ParticleMetricLift
import ParticleMetricFull
import ParticleMetricTable
import ParticleMetricReading
import ParticleMetricDefinite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Compute the nine entries in the same frame that supplies
    totality, positivity and the cycle-invariant reading. -/
theorem particle_metric_group (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (neg : IntrinsicSum Q e g o)
    (xx : ap_value Q e o x x r) (yy : ap_value Q e o y y r) (zz : ap_value Q e o z z r)
    (xy : ap_value Q e o x y e) (yx : ap_value Q e o y x e) (xz : ap_value Q e o x z e)
    (zx : ap_value Q e o z x e) (yz : ap_value Q e o y z g) (zy : ap_value Q e o z y g)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pu : PowerSpace Q e o K r U') (pv : PowerSpace Q e o K r V') (pw : PowerSpace Q e o K r W')
    (ux : U' x e) (uy : U' y o) (uz : U' z o) (vx : V' x o) (vy : V' y e) (vz : V' z o)
    (wx : W' x o) (wy : W' y o) (wz : W' z e)
    (pd : PowerSpace Q e o K r D') (dx : D' x e) (dy : D' y e) (dz : D' z e)
    (total : Equivalent (SectionAdd Q U' (SectionAdd Q V' W')) D')
    (ck : TableAction K R') (cl : TableAction L R')
    (uv : SectionMove R' U' V') (vw : SectionMove R' V' W') (wu : SectionMove R' W' U')
    (synth : ∀ a b c, Aligned Q e a → Aligned Q e b → Aligned Q e c →
      let H' := SectionAdd Q (SectionScale Q e o a U')
        (SectionAdd Q (SectionScale Q e o b V') (SectionScale Q e o c W'))
      PowerSpace Q e o K r H' ∧ H' x a ∧ H' y b ∧ H' z c ∧
      ∀ J', PowerSpace Q e o K r J' → J' x a → J' y b → J' z c → Equivalent H' J') :
    ((∀ H' I', PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
      ∃ a, ColumnPair Q e o K r H' I' a) ∧
    (∀ H' I' a b, PowerSpace Q e o K r I' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r H' I' b → SameRow Q a b) ∧
    (∀ y, ∃ C', QuadraticColumn Q e o K r y C' ∧
      (∀ J', QuadraticColumn Q e o K r y J' → Equivalent C' J') ∧
      ∀ H' a, PowerSpace Q e o K r H' → (ColumnPair Q e o K r H' C' a ↔ H' y a)) ∧
    (∀ H' I' a b, ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r I' H' b →
      am_star Q e o a b) ∧
    (∀ T' H' I' F' G' a, TableAction K T' → SectionMove T' H' F' → SectionMove T' I' G' →
      ColumnPair Q e o K r H' I' a → ColumnPair Q e o K r F' G' a) ∧
    (∀ H', PowerSpace Q e o K r H' →
      ((∀ I', PowerSpace Q e o K r I' → ColumnPair Q e o K r H' I' o) ↔ ∀ x, H' x o)) ∧
    (∀ I' (F : (X → X → Prop) → X → Prop), PowerSpace Q e o K r I' →
      (∀ y C' b c, QuadraticColumn Q e o K r y C' → I' y b → am_star Q e o b c → F C' c) →
      (∀ H' s a b, PowerSpace Q e o K r H' → F H' a → am_mul Q e o s a b →
        F (SectionScale Q e o s H') b) →
      (∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
        F H' a → F J' b → IntrinsicSum Q a b c → F (SectionAdd Q H' J') c) →
      (∀ H' J' a b, PowerSpace Q e o K r H' → F H' a → Equivalent H' J' → SameRow Q a b →
        F J' b) →
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      ∀ H' a, PowerSpace Q e o K r H' → (F H' a ↔ ColumnPair Q e o K r H' I' a))) ∧
    (∀ H', PowerSpace Q e o K r H' →
      ∃ a, ColumnPair Q e o K r H' H' a ∧ ro_real_square Q e o a ∧
        (SameRow Q a o ↔ ∀ x, H' x o)) ∧
    (¬ ColumnPair Q e o K r U' V' o ∧ ¬ ColumnPair Q e o K r V' W' o ∧
      ¬ ColumnPair Q e o K r W' U' o) ∧
    ∃ s j p h, IntrinsicSum Q t t s ∧ am_mul Q e o s t j ∧ am_mul Q e o j t p ∧
      IntrinsicSum Q k e h ∧ ¬ SameRow Q p o ∧
      (∀ H' a b, PowerSpace Q e o K r H' → ColumnPair Q e o K r H' D' a →
        CyclicMean Q e o t x y z H' b → am_mul Q e o s a b) ∧
      (∃ α β, am_mul Q e o p α h ∧ am_mul Q e o p β g ∧
      ¬ SameRow Q α o ∧ ¬ SameRow Q β o ∧
      ColumnPair Q e o K r U' U' α ∧ ColumnPair Q e o K r V' V' α ∧
      ColumnPair Q e o K r W' W' α ∧
      ColumnPair Q e o K r U' V' β ∧ ColumnPair Q e o K r V' W' β ∧
      ColumnPair Q e o K r W' U' β ∧
      ColumnPair Q e o K r U' W' β ∧ ColumnPair Q e o K r V' U' β ∧
      ColumnPair Q e o K r W' V' β) := by
  obtain ⟨A',ca,_⟩ := particle_metric_column w kc two three x
  obtain ⟨B',cb,_⟩ := particle_metric_column w kc two three y
  obtain ⟨C',cc,_⟩ := particle_metric_column w kc two three z
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  obtain ⟨l,twelve,_⟩ := am_total w rt k
  obtain ⟨s,six⟩ := (an_group w).reversible.toProbeSum.total t t
  obtain ⟨rr,j,u,v,p,h,lj,st,sl,sum,jv,np,rp,sg,ke,nh,jt⟩ :=
    particle_metric_numbers w two three four twelve six neg
  have rs := an_sum_axis w rt rt six
  have gg := sign_mul w neg (an_swap w neg)
  have te := am_one_right w rt
  have ax := particle_metric_value w kc two three ca xx rr twelve
  have ay := particle_metric_value w kc two three ca yx am_one_left te
  have az := particle_metric_value w kc two three ca zx am_one_left te
  have bx := particle_metric_value w kc two three cb xy am_one_left te
  have by' := particle_metric_value w kc two three cb yy rr twelve
  have bz := particle_metric_value w kc two three cb zy gg te
  have cx := particle_metric_value w kc two three cc xz am_one_left te
  have cy := particle_metric_value w kc two three cc yz gg te
  have cz := particle_metric_value w kc two three cc zz rr twelve
  have eq := particle_metric_lift w kc lp unique six lj st sl sum jv neg rs rp
    ca.1 cb.1 cc.1 pu ax ay az bx by' bz cx cy cz ux uy uz
  have live : ∀ I', PowerSpace Q e o K r I' → ∃ a, ColumnPair Q e o K r U' I' a :=
    fun _ => particle_metric_live w kc two three ca cb cc eq pu rp np rs neg
  have all := particle_metric_full w kc lp two three ck cl uv vw live synth
  have table := particle_metric_table w kc lp two three ca cb cc eq pu rp np rs neg sg nh
    ux uy uz vx vy vz wx wy wz ck uv vw wu
  have mean := particle_metric_mean w kc lp unique six lj (am_closed w st rt) ca cb cc pd
    ax ay az bx by' bz cx cy cz dx dy dz
  obtain ⟨i,tt,_⟩ := am_total w rt t
  have tl := ag_distrib w four tt te twelve
  have pos := particle_metric_definite w kc lp two three all tt tl unique ca cb cc
    ax ay az bx by' bz cx cy cz pu pv pw ux uy uz vx vy vz wx wy wz pd dx dy dz total synth
  refine ⟨particle_metric_laws w kc lp two three all,pos,?_,s,j,p,h,six,st,jt,ke,np,
    fun _ _ _ ph => particle_metric_reading w kc lp two three six st all ca cb cc mean pd ph,table⟩
  obtain ⟨_,_,_,_,_,nb,_,_,_,uv',vw',wu',_⟩ := table
  exact ⟨fun zero => nb (particle_metric_single w kc lp two three all pv uv' zero),
    fun zero => nb (particle_metric_single w kc lp two three all pw vw' zero),
    fun zero => nb (particle_metric_single w kc lp two three all pu wu' zero)⟩

#print axioms particle_metric_group
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
