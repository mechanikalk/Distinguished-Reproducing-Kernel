import BAmClass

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

/-- Fix the entire list before choosing the progression. For each
    mark two distinct retained primes recover its two signs all along
    the progression. Even their squares are in the prefix. At the
    same positions both signs are absent from every larger grid. -/
theorem bam_list (w : rw_marked Q e o f M D P)
    (list : BVList Q e o A B i F) (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) :
    ∃ a m b, rc_count Q e o a ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      rc_count Q e o b ∧ CountDvd Q e o h m ∧
      ∀ X₀ Y₀, F X₀ Y₀ →
        ∃ q₁ q₂ l₁ l₂, CountPrime Q e o q₁ ∧ CountPrime Q e o q₂ ∧ ¬ SameRow Q q₁ q₂ ∧
          ¬ CountDvd Q e o q₁ h ∧ ¬ CountDvd Q e o q₂ h ∧
          CountDvd Q e o q₁ m ∧ CountDvd Q e o q₂ m ∧
          am_mul Q e o q₁ q₁ l₁ ∧ am_mul Q e o q₂ q₂ l₂ ∧
          ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
            Within Q e o b c → CongruentCount Q e o m c a →
            Within Q e o l₁ c ∧ Within Q e o l₂ c ∧ BVAt Q e o q₁ Y₀ c ∧
            (∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → BVAt Q e o q₂ Z₀ c) ∧
            ∀ p, CountPrime Q e o p → Smaller Q e o c p →
              ¬ BVAt Q e o p Y₀ c ∧ ∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → ¬ BVAt Q e o p Z₀ c := by
  refine list (fun _ F => ∃ a m b, rc_count Q e o a ∧ rc_count Q e o m ∧ ¬ SameRow Q m o ∧
      rc_count Q e o b ∧ CountDvd Q e o h m ∧
      ∀ X₀ Y₀, F X₀ Y₀ →
        ∃ q₁ q₂ l₁ l₂, CountPrime Q e o q₁ ∧ CountPrime Q e o q₂ ∧ ¬ SameRow Q q₁ q₂ ∧
          ¬ CountDvd Q e o q₁ h ∧ ¬ CountDvd Q e o q₂ h ∧
          CountDvd Q e o q₁ m ∧ CountDvd Q e o q₂ m ∧
          am_mul Q e o q₁ q₁ l₁ ∧ am_mul Q e o q₂ q₂ l₂ ∧
          ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
            Within Q e o b c → CongruentCount Q e o m c a →
            Within Q e o l₁ c ∧ Within Q e o l₂ c ∧ BVAt Q e o q₁ Y₀ c ∧
            (∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → BVAt Q e o q₂ Z₀ c) ∧
            ∀ p, CountPrime Q e o p → Smaller Q e o c p →
              ¬ BVAt Q e o p Y₀ c ∧ ∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → ¬ BVAt Q e o p Z₀ c) ?_ ?_
  · intro _ _
    exact ⟨e,h,o,count_one w,hh,nh,rc_null am_refl,cd_self w hh,fun _ _ no => no.elim⟩
  rintro _ _ H x y ⟨a,m,b,ha,hm,nm,hb,hm₁,old⟩ _ pt _
  obtain ⟨z,neg,_⟩ := (an_group w).inverse y
  obtain ⟨s,t,l,hs,ht,nt,hl,mt,q,L,hq,qm,qt,qq,left⟩ := bam_refine w ha hm nm pt.2.1
  obtain ⟨u,v,k,hu,hv,nv,hk,tv,p,P₀,hp,pt',pv,pp,right⟩ :=
    bam_refine w hs ht nt (bcu_reverse w pt neg).2.1
  obtain ⟨r,hr,both⟩ := bb_middle_after w hb hl
  obtain ⟨g,hg,all⟩ := bb_middle_after w hr hk
  have ht₁ := cd_trans w hm₁ mt
  have mv := cd_trans w mt tv
  refine ⟨u,v,g,hu,hv,nv,hg,cd_trans w ht₁ tv,?_⟩
  rintro X₀ Y₀ (prior|⟨_,Yy⟩)
  · obtain ⟨j,n,J,N,hj,hn,jn,jh,nh',jm,mn,jj,nn,seen⟩ := old X₀ Y₀ prior
    refine ⟨j,n,J,N,hj,hn,jn,jh,nh',cd_trans w jm mv,cd_trans w mn mv,jj,nn,?_⟩
    intro c hc nc gc cu
    obtain ⟨rc,kc,_⟩ := all c gc
    obtain ⟨bc,lc,_⟩ := both c rc
    have cs := (right c hc nc kc cu).1
    exact seen c hc nc bc (left c hc nc lc cs).1
  have qp : ¬ SameRow Q q p := fun eq => pt' (cd_move w qt eq am_refl)
  refine ⟨q,p,L,P₀,hq,hp,qp,fun qh => qm (cd_trans w qh hm₁),
    fun ph => pt' (cd_trans w ph ht₁),cd_trans w qt tv,pv,qq,pp,?_⟩
  intro c hc nc gc cu
  obtain ⟨rc,kc,_⟩ := all c gc
  obtain ⟨_,lc,_⟩ := both c rc
  obtain ⟨cs,Pc,zc,nz⟩ := right c hc nc kc cu
  obtain ⟨_,Lc,yc,ny⟩ := left c hc nc lc cs
  have same : ∀ Z₀, IntrinsicSum Q Y₀ Z₀ o → SameRow Q Z₀ z :=
    fun _ YZ => (an_group w).cancel ((ag_rows w Yy am_refl am_refl).mp YZ) neg am_refl
  refine ⟨Lc,Pc,bv_at_move w yc (am_rev Yy) am_refl,
    fun _ YZ => bv_at_move w zc (am_rev (same _ YZ)) am_refl,?_⟩
  intro f' hf cf
  exact ⟨fun seen => ny f' hf cf (bv_at_move w seen Yy am_refl),
    fun _ YZ seen => nz f' hf cf (bv_at_move w seen (same _ YZ) am_refl)⟩

#print axioms bam_list
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
