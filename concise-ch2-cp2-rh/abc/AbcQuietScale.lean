import AbcQuietIndices

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {E N Y U V I K B H : X}

/-- U codes for all selected heights through 2N. V blocks of I
    consecutive heights fit in the upper half, with U<V. -/
def AbcQuietScale (Q : X → X → Prop) (e o k a b h N Y U V I : X) : Prop :=
  rc_count Q e o U ∧ (¬ SameRow Q U o) ∧ rc_count Q e o V ∧
  rc_count Q e o I ∧ (¬ SameRow Q I o) ∧ Smaller Q e o U V ∧
  (∃ B H, rc_count Q e o B ∧ Smaller Q e o e B ∧
    rpow_at Q e o B h H ∧ Within Q e o Y H ∧
    rpow_at Q e o B a V ∧ rpow_at Q e o B b I) ∧
  (∃ x y z, am_mul Q e o I V x ∧ Smaller Q e o x N ∧
    am_mul Q e o U U y ∧ Smaller Q e o y N ∧
    am_mul Q e o I I z ∧ Smaller Q e o Y z) ∧
  AbcSmoothCodes Q e o U (fun c => AbcEarlyHeight Q e o k c ∧ Within Q e o c Y)

/-- Transfer the exact exponent inequalities back to the same
    height interval, including when its endpoints are between powers. -/
theorem abc_quiet_sizes (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B)
    (hn : rc_count Q e o n) (nn : IntrinsicSum Q n n h)
    (an' : Within Q e o a n) (nb : Smaller Q e o n b)
    (Ba : rpow_at Q e o B a V) (Bb : rpow_at Q e o B b I)
    (Bh : rpow_at Q e o B h H) (hY : rc_count Q e o Y) (YH : Within Q e o Y H)
    (hN : rc_count Q e o N) (IV : am_mul Q e o I V x) (xN : Smaller Q e o x N)
    (hU : rc_count Q e o U) (UV : Smaller Q e o U V) :
    ∃ y z, am_mul Q e o U U y ∧ Smaller Q e o y N ∧
      am_mul Q e o I I z ∧ Smaller Q e o Y z := by
  have nB := abc_digits_base_live w eB
  have hI := abc_power_count w hB Bb
  have hV := abc_power_count w hB Ba
  obtain ⟨A,Bn,hA,nA,_⟩ := abc_power w hB nB hn
  have AA := (rpow_add_iff w Bn Bn nn).mp Bh
  have AI := (abc_index_strict w hB eB Bn Bb).mp nb
  obtain ⟨d,hd,nd,Ad⟩ := AI
  have VI := within_trans w (abc_index_power w hB nB an' Ba Bn)
    (show Within Q e o A I from ⟨d,hd,Ad⟩)
  obtain ⟨m,hm,_,Um⟩ := UV
  have le : Within Q e o U V := ⟨m,hm,Um⟩
  obtain ⟨y,hy,UU⟩ := cd_mul w hU hU
  have yx := abc_mul_mono w hU hV (within_trans w le VI) le UU IV
  obtain ⟨z,hz,II⟩ := cd_mul w hI hI
  obtain ⟨p,_,Ap⟩ := cd_mul w hA hI
  have Hp := (abc_dilate w hA hI hA nA AA Ap).mp ⟨d,hd,nd,Ad⟩
  have pz := abc_mul_mono w hA hI ⟨d,hd,Ad⟩ (abc_within_self w I) Ap II
  have Hz := (abc_order w hz (abc_power_count w hB Bh)).resolve_left
    (fun zH => read_no_back w Hp (within_trans w pz zH))
  exact ⟨y,z,UU,abc_smooth_above w hy hN yx xN,II,abc_smooth_above w hY hz YH Hz⟩

/-- First choose both thresholds, then take any N above them.
    The root of 2N gives one base for the coding and block tests. -/
theorem abc_quiet_scale (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (idx : AbcQuietIndices Q e o k t E m g l n h i a b K)
    (hm : rc_count Q e o m) (hg : rc_count Q e o g) (hn : rc_count Q e o n)
    (ha : rc_count Q e o a) (hb : rc_count Q e o b)
    (gh : Within Q e o g h) (an' : Within Q e o a n) :
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ N Y, rc_count Q e o N → Smaller Q e o Z N → IntrinsicSum Q N N Y →
        ∃ U V I, AbcQuietScale Q e o k a b h N Y U V I := by
  obtain ⟨two,_,mk,kl,ml,nn,gE,ia,ntb,ab,Kh⟩ := idx
  have hh := count_add w hn hn nn
  have hE := rc_succ (count_one w) two
  have hK := count_add w ha hb ab
  obtain ⟨T,hT,nT,all⟩ := abc_quiet_width w hh
  obtain ⟨F,hF,_,room⟩ := abc_ceiling_room w two (count_one w) hh hK
    ⟨e,count_one w,am_one_live w,Kh⟩ E hE
  obtain ⟨Z,TF⟩ := (an_group w).reversible.toProbeSum.total T F
  have hZ := count_add w hT hF TF
  refine ⟨Z,hZ,abc_add_live w hT hF nT TF,?_⟩
  intro N Y hN ZN NN
  have hY := count_add w hN hN NN
  have NY : Within Q e o N Y := ⟨N,hN,NN⟩
  have ZY := (abc_order w hY hZ).resolve_left (fun YZ => read_no_back w ZN (within_trans w NY YZ))
  have FY := abc_smooth_above w hF hY ⟨T,hT,an_swap w TF⟩ ZY
  obtain ⟨B,H,x,p,hB,EB,eB,Bh,YH,BK,hx,_,Ex,pY⟩ := room Y hY FY
  have nB := abc_digits_base_live w eB
  have hH := abc_power_count w hB Bh
  have TH := abc_smooth_above w hT hH (show Within Q e o T Z from ⟨F,hF,TF⟩)
    ((abc_order w hH hZ).resolve_left (fun HZ => read_no_back w ZY (within_trans w YH HZ)))
  obtain ⟨s,Bg,hs,_⟩ := abc_power w hB nB hg
  obtain ⟨V,Ba,hV,_⟩ := abc_power w hB nB ha
  obtain ⟨I,Bb,hI,nI,_⟩ := abc_power w hB nB hb
  have IV := (rpow_add_iff w Bb Ba (an_swap w ab)).mp BK
  have xN := smaller_cancel w hx hN hE Ex ((ri_double w two).mpr NN) pY
  obtain ⟨C,W,U,BB,CC,Ws,hU,nU,UV⟩ := abc_quiet_cost w two hB EB Bg gE ia Ba
  obtain ⟨y,z,sz⟩ := abc_quiet_sizes w hB eB hn nn an' ⟨t,ht,nt,ntb⟩
    Ba Bb Bh hY YH hN IV xN hU UV
  obtain ⟨q,u,ss,ql,Hu⟩ := abc_quiet_powers w hB nB hm hk (rc_succ hk kl) mk ml nn Bg Bh
  obtain ⟨A,cover,read⟩ := abc_quiet_codes w kl hH hs (abc_index_power w hB nB gh Bg Bh)
    ss ql Hu hB nB BB CC Ws (all B H hB Bh TH)
  exact ⟨U,V,I,hU,nU,hV,hI,nI,UV,⟨B,H,hB,eB,Bh,YH,Ba,Bb⟩,⟨x,y,z,IV,xN,sz⟩,
    A,fun c hit => cover c ⟨hit.1,within_trans w hit.2 YH⟩,read⟩

#print axioms AbcQuietScale
#print axioms abc_quiet_sizes
#print axioms abc_quiet_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
