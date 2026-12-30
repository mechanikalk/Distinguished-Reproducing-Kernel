import BObCell
import BObRead
import BObRamp
import BObLimit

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

/-- The adjacent cuts have zero error at two. Elsewhere we keep
    the bound from the two interpolation remainders. -/
theorem bob_sum (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (edge : BObEdge Q e o G r c z) (total : BOTotal Q e o G r y)
    (cost : BOScan Q e o (BSmSize Q e o G) o r h)
    (cy : am_mul Q e o c y u)
    (hg : rc_count Q e o g)
    (price : IntrinsicSum Q c c g ∨ (SameRow Q g o ∧ IntrinsicSum Q e e r))
    (gj : am_mul Q e o g h j) : BCnGap Q e o u z j := by
  obtain ⟨s,t,N,R,T,x,x',a,b,rs,st,rs',Nt,rr,tt,first,second,Tx,Rx,az⟩ := edge
  have grp := an_group w
  have hs := rc_succ hr rs
  have ht := rc_succ hs st
  have hc := count_mul w (count_mul w hr hs rs') ht Nt
  obtain ⟨M',_,st'⟩ := cd_mul w hs ht
  obtain ⟨n,hn,nN,left⟩ := bob_read w data hr nr rs rs' first
  obtain ⟨m,hm,mM,tail'⟩ := bob_read w data hs (roc_live w hr rs) st st' second
  have right := bob_shorten w data hs st st' hm mM hr rs tail'
  have extra := bob_ramp w data hr nr rs total
  obtain ⟨l,au⟩ := grp.reversible.toProbeSum.total a u
  obtain ⟨p,bp,small⟩ := blong_join w (count_mul w ht ht tt) hc (count_mul w hr hr rr) hg
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      bob_cell w data hr rs st rs' st' rr tt Nt hg price hn nN hm mM)
    left extra right cost Tx cy Rx gj au
  exact ⟨p,an_swap w (az_difference w bp au az),small⟩

/-- At an arbitrary positive endpoint, the error is at most
    the first absolute sum times twice the common scale. -/
theorem bob_balance (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (edge : BObEdge Q e o G r c z) (total : BOTotal Q e o G r y)
    (cost : BOScan Q e o (BSmSize Q e o G) o r h)
    (cy : am_mul Q e o c y u) (ch : am_mul Q e o c h v)
    (vv : IntrinsicSum Q v v j) : BCnGap Q e o u z j := by
  have grp := an_group w
  have hc := (bob_valid w data hr nr edge).1
  obtain ⟨g,cc⟩ := grp.reversible.toProbeSum.total c c
  have hg := count_add w hc hc cc
  obtain ⟨j',gh,_⟩ := am_total w (cd_axis w hg) h
  have gj := am_move w gh am_refl am_refl (grp.single (ad_right w grp cc ch ch gh) vv)
  exact bob_sum w data hr nr edge total cost cy hg (.inl cc) gj

/-- At every actual depth the error is negligible at scale c r².
    The difference can be tested without any earlier growth hypothesis. -/
theorem bob_small (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BOThin Q e o G ↔ BObSmall Q e o G := by
  have data := (bo_layer w (bu_reading w hA hB mask).1 path).2
  exact bob_limit w data (bmag_small w hA hB mask nh path)
    (fun _ _ _ _ _ _ _ hr nr edge total cost cy ch _ => bob_balance w data hr nr edge total cost cy ch)
    (fun _ => bob_supply w data) (fun _ _ _ => bob_valid w data)

#print axioms bob_sum
#print axioms bob_balance
#print axioms bob_small
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
