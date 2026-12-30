import BAmGap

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Lift the residue of the ordinate to any later member of that
    residue class, without reducing it to the original cell. -/
theorem bam_lift (w : rw_marked Q e o f M D P)
    (hq : CountPrime Q e o q) (aq : Smaller Q e o a q)
    (qc : Within Q e o q c) (ca : CongruentCount Q e o q c a)
    (ya : BVAt Q e o q y a) : BVAt Q e o q y c := by
  obtain ⟨s,hs,_,as'⟩ := aq
  obtain ⟨v,hv,av⟩ := within_trans w ⟨s,hs,as'⟩ qc
  have nv := (bcv_null w hq (.inl hv)).mpr (bhc_signed
    (residue_gap_dvd w hq.1 hv av (residue_symm ca)))
  obtain ⟨u,au,nu⟩ := ya
  obtain ⟨g,cg⟩ := (an_group w).reversible.onto c y
  obtain ⟨t,vg⟩ := (an_group w).reversible.toProbeSum.total v g
  have tu := (an_group w).cancel (az_rotate w av vg cg) au am_refl
  exact ⟨g,cg,bv_null_diff w hq nv nu ((ag_rows w am_refl am_refl tu).mp vg)⟩

/-- Refine any given class so that a fixed rational ordinate
    returns at one earlier prime but cannot be represented
    there by any prime greater than the current count. -/
theorem bam_refine (w : rw_marked Q e o f M D P)
    (ha : rc_count Q e o a) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (hy : ZRational Q e o y) :
    ∃ s t b, rc_count Q e o s ∧ rc_count Q e o t ∧ ¬ SameRow Q t o ∧
      rc_count Q e o b ∧ CountDvd Q e o m t ∧
      ∃ q l, CountPrime Q e o q ∧ ¬ CountDvd Q e o q m ∧ CountDvd Q e o q t ∧
      am_mul Q e o q q l ∧ ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
        Within Q e o b c → CongruentCount Q e o t c s →
        CongruentCount Q e o m c a ∧ Within Q e o l c ∧ BVAt Q e o q y c ∧
          ∀ p, CountPrime Q e o p → Smaller Q e o c p → ¬ BVAt Q e o p y c := by
  obtain ⟨j,hj,past⟩ := bor_past w hy
  obtain ⟨d,u,hd,nd,hu,dy⟩ := hy
  obtain ⟨l,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have hl := count_add w hd hd dd
  obtain ⟨i,hi,join₁⟩ := bb_middle_after w hm hl
  obtain ⟨f',_,q,_,if',_,hq,qf,_⟩ := bqr_room w hi
  obtain ⟨mf,lf,_⟩ := join₁ f' if'
  have qm : ¬ CountDvd Q e o q m := fun hit =>
    qf (within_trans w (divisor_within w hq.1 nm hit) mf)
  have qd : ¬ CountDvd Q e o q d := fun hit => qf
    (within_trans w (divisor_within w hq.1 nd hit) (within_trans w ⟨d,hd,dd⟩ lf))
  have lq := (bds_bound w (.inl hl) hq.1).resolve_left (by
    rintro ⟨z,hz,_,qz⟩
    exact qf (within_trans w ⟨z,hz,qz⟩ lf))
  obtain ⟨r,hr,rq,yr⟩ := bv_reduce w hq hd qd hu dy
  obtain ⟨t,ht,mq⟩ := cd_mul w hm hq.1
  obtain ⟨s,hs,_,_,_,all⟩ := count_crt w hm hq.1 nm hq.2.1 mq (bam_coprime w hq qm) ha hr
  obtain ⟨k,hk,uk⟩ : ∃ k, rc_count Q e o k ∧ Box Q e o u k := by
    rcases hu with hu|⟨k,hk,ku⟩
    · exact ⟨u,hu,be_self w hu⟩
    exact ⟨k,hk,k,hk,bo_inside w,.inr ku⟩
  obtain ⟨z,hz,join₂⟩ := bb_middle_after w hj hk
  obtain ⟨i₁,hi₁,qq⟩ := cd_mul w hq.1 hq.1
  obtain ⟨b,hb,join₃⟩ := bb_middle_after w hi₁ hz
  refine ⟨s,t,b,hs,ht,aq_live w mq nm hq.2.1,hb,⟨q,hq.1,mq⟩,
    q,i₁,hq,qm,⟨m,hm,aq_comm w mq (cd_axis w hq.1)⟩,qq,?_⟩
  intro c hc nc bc cs
  obtain ⟨ic,zc,_⟩ := join₃ c bc
  have qc := within_trans w (divisor_within w hq.1 (aq_live w qq hq.2.1 hq.2.1)
    ⟨q,hq.1,qq⟩) ic
  obtain ⟨jc,kc,_⟩ := join₂ c zc
  obtain ⟨ca,cr⟩ := (all c).1.mpr cs
  obtain ⟨v,_,dc⟩ := cd_mul w hd hc
  have cv := be_mono w hc (be_pos w hd nd) (am_one_right w (cd_axis w hc))
    (aq_comm w dc (cd_axis w hc))
  have bound := be_extent w (within_trans w kc cv) uk
  have yc := bam_lift w hq rq qc cr yr
  exact ⟨ca,ic,yc,fun p hp cp yp => past c hc nc jc
    (bam_gap_two w hd nd dy hc dc bound dd lq hq hp qc cp yc yp)⟩

#print axioms bam_lift
#print axioms bam_refine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
