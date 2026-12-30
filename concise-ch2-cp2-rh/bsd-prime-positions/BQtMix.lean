import BQtResolve
import BQtNext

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

/-- The comparison uses only the two grid indices and the two spacing
    scans. The weights s and t solve s + (a + 1) = p and t = b + 1. -/
def BQtMix (Q : X → X → Prop) (e o : X) (H : X → X → Prop)
    (p q a b n m k d z : X) : Prop :=
  ∃ s t i u v g h l r, rc_count Q e o s ∧ IntrinsicSum Q a e i ∧
    IntrinsicSum Q s i p ∧ IntrinsicSum Q b e t ∧
    BKAt Q e o H n p u ∧ BKAt Q e o H m q v ∧
    am_mul Q e o t p g ∧ am_mul Q e o s q h ∧ IntrinsicSum Q g h k ∧
    am_mul Q e o s t d ∧ am_mul Q e o t u l ∧ am_mul Q e o s v r ∧
    IntrinsicSum Q l r z

/-- At consecutive quotients the two first sums cancel down to one
    entry. Its multiplier d never exceeds the total multiplier k. -/
theorem bqt_mix (w : rw_marked Q e o f M D P) (data : BOData Q e o H)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (hq : rc_count Q e o q) (nq : ¬ SameRow Q q o)
    (hn : rc_count Q e o n) (hm : rc_count Q e o m)
    (nc : ¬ SameRow Q c o) (cj : IntrinsicSum Q c e j)
    (left : CountDivision Q e o p n c a) (right : CountDivision Q e o q m j b)
    (total : BOTotal Q e o H c x) (hit : H j r) :
    ∃ k d z y h, BQtMix Q e o H p q a b n m k d z ∧
      rc_count Q e o k ∧ ¬ SameRow Q k o ∧ rc_count Q e o d ∧ Within Q e o d k ∧
      am_mul Q e o k x y ∧ am_mul Q e o d r h ∧ IntrinsicSum Q y h z := by
  obtain ⟨u,obs⟩ := (bk_at_data w data hn).1 p hp np
  obtain ⟨g,obs'⟩ := (bk_at_data w data hm).1 q hq nq
  obtain ⟨y,px,_⟩ := am_total w (cd_axis w hp) x
  obtain ⟨z,qx,_⟩ := am_total w (cd_axis w hq) x
  obtain ⟨s,i,l,a',hs,ai,si,scan,sl,ua⟩ := bor_balance w data hp np hn left nc obs total px
  obtain ⟨v,t,b',more,bt,tv,zb⟩ := bqt_next w data hq nq hm left.1 cj right obs' total qx
  have lr := bk_next w data left.1 cj scan hit more
  have ht := rc_succ right.2.1 bt
  obtain ⟨i',hi,tp⟩ := cd_mul w ht hp
  obtain ⟨j',hj,sq⟩ := cd_mul w hs hq
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i' j'
  have hk := count_add w hi hj ij
  have nk : ¬ SameRow Q k o := fun ko => aq_live w tp (roc_live w right.2.1 bt) np
    (ro_proper w (roc_nonnegative w hi) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl ko).mp ij)).1
  obtain ⟨d,hd,st⟩ := cd_mul w hs ht
  have sp : Within Q e o s p := ⟨i,rc_succ left.2.1 ai,si⟩
  have dk := within_trans w (be_mono w ht sp (aq_comm w st (cd_axis w ht)) tp) ⟨j',hj,ij⟩
  obtain ⟨m',tu,_⟩ := am_total w (cd_axis w ht) u
  obtain ⟨n',sg,_⟩ := am_total w (cd_axis w hs) g
  obtain ⟨c',mn⟩ := (an_group w).reversible.toProbeSum.total m' n'
  obtain ⟨h',dr,_⟩ := am_total w (cd_axis w hd) r
  obtain ⟨f',kx,_⟩ := am_total w (cd_axis w hk) x
  exact ⟨k,d,c',f',h',⟨s,t,i,u,g,i',j',m',n',hs,ai,si,bt,obs,obs',tp,sq,ij,st,tu,sg,mn⟩,
    hk,nk,hd,dk,kx,dr,bqt_resolve w hs ht px qx sl tv ua zb lr tp sq ij st tu sg mn dr kx⟩

#print axioms BQtMix
#print axioms bqt_mix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
