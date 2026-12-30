import BClBounds
import BClSave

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

/-- Measure cancellation on a single row at a single cut. -/
def BClLoss (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (m a x c : X) : Prop :=
  BOTotal Q e o (BSmSize Q e o F) m a ∧ BSmSize Q e o (BOTotal Q e o F) m x ∧
    rc_count Q e o c ∧ IntrinsicSum Q x c a

/-- The two comparisons use the same loss, endpoint and row. -/
def BClOften (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (K' L' : X) : Prop :=
  ∀ b, rc_count Q e o b →
    ∃ m a x c r u v, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o b m ∧
      BClLoss Q e o F m a x c ∧ am_mul Q e o m m r ∧ am_mul Q e o K' c u ∧
      am_mul Q e o L' c v ∧ Within Q e o r u ∧ Within Q e o a v

theorem bcl_late (w : rw_marked Q e o f M D P) {K' L' : X}
    (data : BOData Q e o F) (small : BCrSmall Q e o (BSmSize Q e o F))
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (flip : BClFlip Q e o F d)
    (two : IntrinsicSum Q e e p) (td : am_mul Q e o p d l)
    (dd : am_mul Q e o l l q) (dq : am_mul Q e o l q L')
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) (qk : am_mul Q e o q k K')
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (ba : Within Q e o b a)
    (first : BOScan Q e o (BSmSize Q e o F) o a u)
    (ku : am_mul Q e o k u v) (av : Within Q e o a v) :
    ∃ m a x c r u v, rc_count Q e o m ∧ ¬ SameRow Q m o ∧ Within Q e o b m ∧
      BClLoss Q e o F m a x c ∧ am_mul Q e o m m r ∧ am_mul Q e o K' c u ∧
      am_mul Q e o L' c v ∧ Within Q e o r u ∧ Within Q e o a v := by
  have hp := rc_succ (count_one w) two
  have np := ri_two_live w two
  have hl := count_mul w hp hd td
  have nl := aq_live w td np nd
  have pl := divisor_within w hp nl ⟨d,hd,td⟩
  have mag := bmag_size_data w data
  have pos : ∀ i a, rc_count Q e o i → ¬ SameRow Q i o →
      BSmSize Q e o F i a → rc_count Q e o a := fun _ _ _ _ hit => hit.1
  obtain ⟨n,m,x,y,z,t,hn,nn,bn,dn,left,last,kx,nz,qx,yt⟩ :=
    bcl_stop w mag pos small hk nk hl two pl dd ha na ba first ku av
  have hm := count_mul w hl hn dn
  have nm := aq_live w dn nl nn
  have bm := within_trans w bn (divisor_within w hn nm ⟨l,hl,aq_comm w dn (cd_axis w hn)⟩)
  obtain ⟨i,add⟩ := (an_group w).reversible.toProbeSum.total n n
  have hi := count_add w hn hn add
  have pi' := (ri_double w two).mpr add
  have di := bhc_assoc w (aq_comm w td (cd_axis w hd)) pi' dn
  obtain ⟨j,cost⟩ := bo_exists w (bo_sum_data w mag) (rc_null am_refl) hi
  obtain ⟨g,full⟩ := bo_exists w (bo_sum_data w mag) (rc_null am_refl) hm
  obtain ⟨h,abs⟩ := (bmag_size_data w (bo_sum_data w (bo_sum_data w data))).1 m hm nm
  obtain ⟨c,hc,loss,jc⟩ := bcl_save w data hd nd flip hi (aq_live w pi' np nn) di cost full abs
  have hx := (biv_seen w left (fun _ _ _ _ _ hit => hit.1)).1
  have hy := (biv_seen w last (fun _ _ _ _ _ hit => hit.1)).1
  obtain ⟨a₁,_,nx⟩ := cd_mul w hn hx
  obtain ⟨b₁,_,my⟩ := cd_mul w hm hy
  have ac := within_trans w (bcl_floor w mag pos hn add left cost nx) jc
  have gb := bcl_ceiling w mag pos hm last full my
  have hq := count_mul w hl hl dd
  obtain ⟨r,_,sq⟩ := cd_mul w hm hm
  obtain ⟨s,_,Kc⟩ := cd_mul w (count_mul w hq hk qk) hc
  obtain ⟨v₁,_,Lc⟩ := cd_mul w (count_mul w hl hq dq) hc
  exact ⟨m,g,h,c,r,s,v₁,hm,nm,bm,⟨full,abs,hc,loss⟩,sq,Kc,Lc,
    bcl_bounds w hn hl hk hx dd qk dq dn kx nz qx yt nx ac my gb sq Kc Lc⟩

#print axioms BClLoss
#print axioms BClOften
#print axioms bcl_late
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
