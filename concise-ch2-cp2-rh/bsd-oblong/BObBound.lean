import BObCancel
import BObWeight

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

/-- The two squared factors act on errors no bigger than d².
    After multiplying, both errors lie below d times 2r(r+1)(r+2). -/
theorem bob_bound (w : rw_marked Q e o f M D P) {R T : X}
    (hr : rc_count Q e o r) (rs : IntrinsicSum Q r e s) (st : IntrinsicSum Q s e t)
    (rs' : am_mul Q e o r s N) (rr : am_mul Q e o r r R) (tt : am_mul Q e o t t T)
    (Nt : am_mul Q e o N t c) (cc : IntrinsicSum Q c c g)
    (hd : rc_count Q e o d) (dr : Within Q e o d r)
    (dd : am_mul Q e o d d a) (dg : am_mul Q e o d g b)
    (ha : rc_count Q e o x) (hb : rc_count Q e o y)
    (xa : Within Q e o x a) (ya : Within Q e o y a)
    (Tx : am_mul Q e o T x u) (Ry : am_mul Q e o R y v) :
    Box Q e o u b ∧ Box Q e o v b := by
  have hs := rc_succ hr rs
  have ht := rc_succ hs st
  have hT := count_mul w ht ht tt
  have hR := count_mul w hr hr rr
  have hN := count_mul w hr hs rs'
  have hc := count_mul w hN ht Nt
  have hA := count_mul w hd hd dd
  obtain ⟨l,hl,rt⟩ := cd_mul w hr ht
  obtain ⟨j,_,Tr⟩ := cd_mul w hT hr
  obtain ⟨k,_,Td⟩ := cd_mul w hT hd
  obtain ⟨p,_,Ta⟩ := cd_mul w hT hA
  obtain ⟨q,_,Ra⟩ := cd_mul w hR hA
  obtain ⟨i,ss⟩ := (an_group w).reversible.toProbeSum.total s s
  have ti : Within Q e o t i := ⟨r,hr,defect_assoc w st (an_swap w rs) ss⟩
  have lt := am_compose w rt tt (aq_comm w Tr (cd_axis w hr))
  have ls := aq_comm w (bhc_assoc w (aq_comm w rs' (cd_axis w hs)) rt Nt) (cd_axis w hl)
  obtain ⟨z,lz,_⟩ := am_total w (cd_axis w hl) i
  have li := am_move w lz am_refl am_refl ((an_group w).single (ag_distrib w ss ls ls lz) cc)
  have jg := be_mono w hl ti lt li
  have kg := within_trans w (be_mono w hT dr Td Tr) jg
  have pb := be_mono w hd kg (packet_commute w Td dd Ta) dg
  have rt' := within_trans w (show Within Q e o r s from ⟨e,count_one w,rs⟩)
    ⟨e,count_one w,st⟩
  have RT := within_trans w (be_mono w hr rt' rr rt)
    (be_mono w ht rt' (aq_comm w rt (cd_axis w ht)) tt)
  have qp := be_mono w hA RT (aq_comm w Ra (cd_axis w hA)) (aq_comm w Ta (cd_axis w hA))
  exact ⟨be_extent w (within_trans w (be_mono w hT xa Tx Ta) pb)
    (be_self w (count_mul w hT ha Tx)),be_extent w
      (within_trans w (be_mono w hR ya Ry Ra) (within_trans w qp pb))
      (be_self w (count_mul w hR hb Ry))⟩

#print axioms bob_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
