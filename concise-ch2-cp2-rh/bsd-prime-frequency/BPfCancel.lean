import BEnReturn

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
variable {E₀ : X → Prop}

/-- In the second moment comparison the two copies of s² n L' occur on
    both sides. Cancel those copies before removing the positive count s.
    If the count is blank the desired product is already blank. -/
theorem bpf_cancel {Y' L' : X} (w : rw_marked Q e o f M D P)
    (hs : rc_count Q e o s) (hn : rc_count Q e o n) (hd : rc_count Q e o d)
    (hy : rc_count Q e o y) (hL : rc_count Q e o L')
    (ss : am_mul Q e o s s c) (nn : am_mul Q e o n L' m)
    (nm : am_mul Q e o n m i) (sm : am_mul Q e o s m j)
    (jj : IntrinsicSum Q j j k) (kd : am_mul Q e o k d l)
    (cn : am_mul Q e o c L' p) (lp : IntrinsicSum Q l p r)
    (cy : am_mul Q e o c y u) (ks : am_mul Q e o k s v)
    (uv : IntrinsicSum Q u v z) (rn : am_mul Q e o r n a)
    (iq : am_mul Q e o i q g) (ag : IntrinsicSum Q a g h)
    (zh : Within Q e o z h) (ns : IntrinsicSum Q n s t)
    (ts : am_mul Q e o t s b) (sn : am_mul Q e o s n x)
    (bx : IntrinsicSum Q b x E) (nq : am_mul Q e o n q J)
    (bound : Within Q e o J E) (de : IntrinsicSum Q d e N)
    (twice : IntrinsicSum Q N N A) (Ai : am_mul Q e o A i B)
    (sy : am_mul Q e o s y Y') : Within Q e o Y' B := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hm := count_mul w hn hL nn
  have hi := count_mul w hn hm nm
  have hj := count_mul w hs hm sm
  have hk := count_add w hj hj jj
  have hN := rc_succ hd de
  have hB := count_mul w (count_add w hN hN twice) hi Ai
  rcases hs_row_cases w s o with so|live
  · exact ⟨B,hB,an_swap w ((rc_add_zero w ((am_zero w sy).mpr (.inl so))).mpr am_refl)⟩
  have mn := aq_comm w nm (cd_axis w hm)
  have ms := aq_comm w sm (cd_axis w hm)
  obtain ⟨X₁,hX,jn⟩ := cd_mul w hj hn
  obtain ⟨C₁,_,js⟩ := cd_mul w hj hs
  obtain ⟨W₁,hW,kn⟩ := cd_mul w hk hn
  have xx := ad_right w grp jj jn jn kn
  have cc := ad_right w grp jj js js ks
  have mx := bhc_assoc w ms sn jn
  have mc := bhc_assoc w ms ss js
  have pn := am_compose w cn (aq_comm w nn (cd_axis w hL)) (aq_comm w mc (cd_axis w (count_mul w hs hs ss)))
  obtain ⟨L₁,_,dW⟩ := cd_mul w hd hW
  have ln := am_compose w (aq_comm w kd (cd_axis w hd)) kn dW
  have LC := ad_right w grp lp ln pn rn
  obtain ⟨Z₁,_,sB⟩ := cd_mul w hs hB
  have AX := packet_commute w (bhc_assoc w sm mn jn) Ai sB
  obtain ⟨U₁,_,NX⟩ := cd_mul w hN hX
  obtain ⟨V₁,_,NW⟩ := cd_mul w hN hW
  have VZ := grp.single (ag_distrib w xx NX NX NW) (ad_right w grp twice NX NX AX)
  have LW := ad_right w grp de dW am_one_left (am_move w NW am_refl am_refl VZ)
  obtain ⟨D₁,mb,_⟩ := am_total w (cd_axis w hm) b
  obtain ⟨R₁,mE,_⟩ := am_total w (cd_axis w hm) E
  have xb := ad_right w grp ns (aq_comm w sn (cd_axis w hn)) ss ts
  have XC := ag_distrib w xb mx mc mb
  have WC := an_swap w (az_rotate w (an_swap w XC) xx (ag_distrib w bx mb mx mE))
  obtain ⟨H₁,aR⟩ := plus a R₁
  have goal := bp_grid w LC WC aR LW cc
  have gR := be_mono w hm bound (bhc_assoc w mn nq iq) mE
  have zH := within_trans w zh (bds_harmonic_add w (bo_inside w) gR ag aR)
  exact be_order w hs live (count_mul w hs hy sy) hB
    (bhc_assoc w ss sy cy) sB (be_skip w uv goal zH)

#print axioms bpf_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
