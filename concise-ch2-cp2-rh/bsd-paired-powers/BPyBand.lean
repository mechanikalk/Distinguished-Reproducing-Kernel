import BPyEvery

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

/-- A single prime p, square d and relative bound L for all passes
    through J. Choose each cutoff before the depth and reading.
    The exponent k counts iterations of the same square. -/
def BPyBand (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (J p : X) : Prop :=
  ∃ d q r l s L', am_mul Q e o p p d ∧ am_mul Q e o J J q ∧ IntrinsicSum Q e e r ∧
    am_mul Q e o r d l ∧ am_mul Q e o l l s ∧ am_mul Q e o l s L' ∧
    rc_count Q e o L' ∧ ¬ SameRow Q L' o ∧
    (∀ i G, BORepeat Q e o F i G → Within Q e o i J →
      BClFlip Q e o G d ∧ BClFraction Q e o G L') ∧
    ∀ k, rc_count Q e o k →
      ∃ a b n t, rpow_at Q e o d k a ∧ rpow_at Q e o q k b ∧ Within Q e o k b ∧
        am_mul Q e o d a n ∧ IntrinsicSum Q n n t ∧ rc_count Q e o t ∧ ¬ SameRow Q t o ∧
        ∀ i G, BORepeat Q e o F i G → Within Q e o i J →
          (∀ x, BSmSize Q e o G a x → Within Q e o b x) ∧
          ∀ m, rc_count Q e o m → Within Q e o t m →
            (∃ y z c, BClLoss Q e o G m y z c) ∧
            ∀ y z c u, BClLoss Q e o G m y z c → am_mul Q e o m b u → Within Q e o u c

theorem bpy_band (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (blank : BUCoeff Q e o A B h p o)
    (two : IntrinsicSum Q e e r) (hr : CountPrime Q e o r) (cut : CountDvd Q e o r h)
    (hJ : rc_count Q e o J) (rJ : Within Q e o r J)
    (ii : am_mul Q e o J J q)
    (gap : ∃ t, rc_count Q e o t ∧ IntrinsicSum Q q q t ∧ Within Q e o t p) :
    BPyBand Q e o (BUCoeff Q e o A B h) J p := by
  obtain ⟨d,hd,pp⟩ := cd_mul w hp.1 hp.1
  have nd := aq_live w pp hp.2.1 hp.2.1
  obtain ⟨l,_,rr⟩ := cd_mul w hr.1 hr.1
  obtain ⟨v,hv,td⟩ := cd_mul w hr.1 hd
  have nv := aq_live w td hr.2.1 nd
  obtain ⟨s,hs,dd⟩ := cd_mul w hv hv
  obtain ⟨L',hL,dq⟩ := cd_mul w hv hs
  have nJ : ¬ SameRow Q J o := by
    rintro jo
    obtain ⟨a,ha,ra⟩ := rJ
    exact hr.2.1 (ro_proper w (roc_nonnegative w hr.1) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl jo).mp ra)).1
  have hq := count_mul w hJ hJ ii
  have nq := aq_live w ii nJ nJ
  have rq := within_trans w rJ (count_square_bound w hJ ii)
  refine ⟨d,q,r,v,s,L',pp,ii,two,td,dd,dq,hL,aq_live w dq nv (aq_live w dd nv nv),?_,?_⟩
  · intro i G path ij
    have flip := bpy_flip w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap
    exact ⟨flip,bcl_fraction w hA hB mask nh hd nd two td dd dq path flip⟩
  intro k hk
  obtain ⟨a,dk,ha⟩ := bmo_pow w hd hk
  obtain ⟨b,qk,_⟩ := bmo_pow w hq hk
  obtain ⟨n,hn,da⟩ := cd_mul w hd ha
  obtain ⟨t,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  have nt := aq_live w ((ri_double w two).mpr nn) hr.2.1
    (aq_live w da nd (bmo_live w nd dk))
  have ht := count_add w hn hn nn
  refine ⟨a,b,n,t,dk,qk,bpy_rate w hq nq two rq qk,da,nn,ht,nt,?_⟩
  intro i G path ij
  refine ⟨fun _ => bpy_stack w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap dk qk,?_⟩
  intro m hm tm
  have nm : ¬ SameRow Q m o := by
    intro mo
    obtain ⟨a,ha,ta⟩ := tm
    exact nt (ro_proper w (roc_nonnegative w ht) (roc_nonnegative w ha)
      ((ag_rows w am_refl am_refl mo).mp ta)).1
  exact ⟨bcl_exact w (bo_layer w (bu_reading w hA hB mask).1 path).2 hm nm,fun _ _ _ _ =>
    bpy_every w hA hB mask hp keep blank hr cut pp rr path hJ nJ ij ii gap dk qk da nn hm tm⟩

#print axioms BPyBand
#print axioms bpy_band
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
