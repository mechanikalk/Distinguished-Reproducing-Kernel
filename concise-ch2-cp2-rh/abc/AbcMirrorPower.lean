import AbcTriLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f c r K s u v x y k l j t p d a b : X}

/-- The two comparisons concern the same lifted height. Put q = p+1
    and use K ≤ c⁴ on the first factor. Then
    (c^k)⁴ K^q ≤ c^q K^p ≤ d⁴ (cs)^q ≤ d⁴ (rK)^q.
    Cancel the positive K^q and reflect the fourth powers. -/
theorem abc_mirror_power (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (hK : rc_count Q e o K) (nK : ¬ SameRow Q K o)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (cc : am_mul Q e o c c u) (uu : am_mul Q e o u u v)
    (Kv : Within Q e o K v) (cs : am_mul Q e o c s x)
    (rK : am_mul Q e o r K y) (xy : Within Q e o x y)
    (kl : IntrinsicSum Q k e l) (lj : IntrinsicSum Q l k j)
    (jt : IntrinsicSum Q j e t) (tp : IntrinsicSum Q t j p)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dd : am_mul Q e o d d a) (aa : am_mul Q e o a a b)
    (bound : AbcEstimate Q e o K s p b) : AbcEstimate Q e o c r k d := by
  rintro A B C ⟨ck,⟨i,ki,ri⟩,dB⟩
  have rl := rpow_move w ri am_refl ((an_group w).single ki kl) am_refl
  have hk := rpow_count ck
  have hj := count_add w (rpow_count rl) hk lj
  have hp := count_add w (rc_succ hj jt) hj tp
  obtain ⟨q,pq⟩ := (an_group w).reversible.toProbeSum.total p e
  have ll := az_rotate w lj kl jt
  have tt := az_rotate w tp jt pq
  have hA := abc_power_count w hc ck
  have hB := abc_power_count w hr rl
  have hC := count_mul w hd hB dB
  obtain ⟨A2,hA2,AA⟩ := cd_mul w hA hA
  obtain ⟨A4,hA4,AA'⟩ := cd_mul w hA2 hA2
  obtain ⟨B2,hB2,BB⟩ := cd_mul w hB hB
  obtain ⟨B4,hB4,BB'⟩ := cd_mul w hB2 hB2
  obtain ⟨C2,hC2,CC⟩ := cd_mul w hC hC
  obtain ⟨C4,hC4,CC'⟩ := cd_mul w hC2 hC2
  have aB := aq_quad w dB dB dd BB CC
  have bB := aq_quad w aB aB aa BB' CC'
  have rt := rpow_add w rl rl ll BB
  have rq := rpow_add w rt rt tt BB'
  obtain ⟨G,hG,cA⟩ := cd_mul w hc hA
  obtain ⟨G2,hG2,GG⟩ := cd_mul w hG hG
  obtain ⟨G4,hG4,GG'⟩ := cd_mul w hG2 hG2
  have cl := rpow_succ ck kl cA
  have ct := rpow_add w cl cl ll GG
  have cq := rpow_add w ct ct tt GG'
  have uA := aq_quad w cA cA cc AA GG
  have vA := aq_quad w uA uA uu AA' GG'
  obtain ⟨F,Kp,hF,nF,_⟩ := abc_power w hK nK hp
  obtain ⟨L,hL,KF⟩ := cd_mul w hK hF
  have Kq := rpow_succ Kp pq KF
  obtain ⟨S,sq,hS,_⟩ := abc_power w hs ns (rc_succ hp pq)
  have ha := count_mul w hd hd dd
  have hb := count_mul w ha ha aa
  obtain ⟨J,hJ,bS⟩ := cd_mul w hb hS
  have FJ := bound F S J ⟨Kp,⟨q,pq,sq⟩,bS⟩
  obtain ⟨R,hR,GS⟩ := cd_mul w hG4 hS
  obtain ⟨T,hT,BL⟩ := cd_mul w hB4 hL
  have RT := abc_power_mono w (count_mul w hc hs cs) (count_mul w hr hK rK) xy
    ((rpow_product w cs cq sq).mpr GS) ((rpow_product w rK rq Kq).mpr BL)
  obtain ⟨P',hP,AK⟩ := cd_mul w hA4 hK
  obtain ⟨V,_,AL⟩ := cd_mul w hA4 hL
  obtain ⟨E,_,GF⟩ := cd_mul w hG4 hF
  have PG := abc_mul_mono w hA4 (count_mul w (count_mul w hc hc cc) (count_mul w hc hc cc) uu)
    (abc_within_self w A4) Kv AK (aq_comm w vA (cd_axis w hA4))
  have VE := abc_mul_mono w hP hF PG (abc_within_self w F) (am_compose w AK KF AL) GF
  obtain ⟨I,_,bR⟩ := cd_mul w hb hR
  obtain ⟨W,_,bT⟩ := cd_mul w hb hT
  have JG := am_compose w bS (aq_comm w GS (cd_axis w hS)) bR
  have EI := abc_mul_mono w hG4 hJ (abc_within_self w G4) FJ GF (aq_comm w JG (cd_axis w hG4))
  have IW := abc_mul_mono w hb hT (abc_within_self w b) RT bR bT
  have CL := am_compose w bB BL bT
  refine (abc_order w hA hC).resolve_right ?_
  intro CA
  obtain ⟨m,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have strict {g h G H : X} (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
      (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o) (gh : Smaller Q e o g h)
      (gg : am_mul Q e o g g G) (hh' : am_mul Q e o h h H) : Smaller Q e o G H :=
    abc_power_strict w hg ng hh nh gh (roc_live w (count_one w) two)
      (rpow_succ (rpow_one w (cd_axis w hg)) two gg)
      (rpow_succ (rpow_one w (cd_axis w hh)) two hh')
  have nA := abc_power_live w hc nc ck
  have nC := aq_live w dB nd (abc_power_live w hr nr rl)
  have CA2 := strict hC nC hA nA CA CC AA
  have CA4 := strict hC2 (aq_live w CC nC nC) hA2 (aq_live w AA nA nA) CA2 CC' AA'
  have WV := (abc_dilate w hC4 hA4 hL (aq_live w KF nK nF)
    (aq_comm w CL (cd_axis w hL)) (aq_comm w AL (cd_axis w hL))).mp CA4
  exact read_no_back w WV (within_trans w VE (within_trans w EI IW))

#print axioms abc_mirror_power
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
