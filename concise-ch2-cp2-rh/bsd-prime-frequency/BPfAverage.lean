import BPfMoment
import BPfYoung
import BPfCancel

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

/-- Use the measured second moment on the same interval as the
    magnitudes. The two mixed terms cancel with no positive lower
    bound assumed for S. -/
theorem bpf_average (w : rw_marked Q e o f M D P)
    (hN : rc_count Q e o n₁) (ht : rc_count Q e o t) (hd : rc_count Q e o d) (hn : rc_count Q e o n)
    (pos : ∀ a y, rc_count Q e o a → ¬ SameRow Q a o → G a y → rc_count Q e o y)
    (linear : ∀ a y, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a n →
      G a y → Within Q e o y n₁)
    (save : ∀ a x y u v, rc_count Q e o a → ¬ SameRow Q a o → Within Q e o a n →
      BODiv Q e o (BPgUnit Q e o t) a x → G a y →
      am_mul Q e o x y u → am_mul Q e o d n₁ v → Within Q e o u v)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n s)
    (read : BOScan Q e o G o n y)
    (nn : am_mul Q e o n n₁ m) (nm : am_mul Q e o n m i)
    (de : IntrinsicSum Q d e N) (twice : IntrinsicSum Q N N A)
    (Ai : am_mul Q e o A i B) (sy : am_mul Q e o s y E) :
    Within Q e o E B := by
  have plus := (an_group w).reversible.toProbeSum.total
  have data := bo_repeat_data w (bpg_unit w ht)
  have square := bl_fold_product w data data
  have hs := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) full
  have hy := bsz_div_scan w pos read
  have hm := count_mul w hn hN nn
  have hi := count_mul w hn hm nm
  obtain ⟨q,squares⟩ := bo_exists w square (rc_null am_refl) hn
  obtain ⟨c,hc,ss⟩ := cd_mul w hs hs
  obtain ⟨j,hj,sm⟩ := cd_mul w hs hm
  obtain ⟨k,jj⟩ := plus j j
  have hk := count_add w hj hj jj
  obtain ⟨l,hl,kd⟩ := cd_mul w hk hd
  obtain ⟨p,hp,cn⟩ := cd_mul w hc hN
  obtain ⟨r,lp⟩ := plus l p
  have hr := count_add w hl hp lp
  obtain ⟨u,cy,left⟩ := bmd_slice_scan w hc read
  obtain ⟨v,ks,right⟩ := bmd_slice_scan w hk full
  obtain ⟨z,uv⟩ := plus u v
  obtain ⟨a,_,rn⟩ := cd_mul w hr hn
  obtain ⟨g,iq,last⟩ := bmd_slice_scan w hi squares
  obtain ⟨h,ag⟩ := plus a g
  obtain ⟨b,ns⟩ := plus n s
  obtain ⟨x,_,bs⟩ := cd_mul w (count_add w hn hs ns) hs
  obtain ⟨J,_,sn⟩ := cd_mul w hs hn
  obtain ⟨L,xJ⟩ := plus x J
  obtain ⟨U',nq,_⟩ := am_total w (cd_axis w hn) q
  have bound := bpf_moment w ht hn full squares ns bs sn xJ nq
  refine bpf_cancel w hs hn hd hy hN ss nn nm sm jj kd cn lp cy ks uv rn iq ag ?_
    ns bs sn xJ nq bound de twice Ai sy
  refine bpf_collect w (bmd_slice_data w data hk) (bmd_slice_data w square hi) hr ?_
    left right last rn uv ag
  rintro a b c g i j ha na an' ⟨y,ay,cy⟩ ⟨x,ax,kx⟩ ⟨q,⟨l,m,al,am',lm⟩,iq⟩ bc rg
  have hy := pos a y ha na ay
  have ya := linear a y ha na an' ay
  have hx := bsz_div_scan w (bpg_pos w) ax
  have xx := am_move w lm (data.2.2 a a l x ha na am_refl al ax)
    (data.2.2 a a m x ha na am_refl am' ax) am_refl
  obtain ⟨u,_,xy⟩ := cd_mul w hx hy
  obtain ⟨z,_,dn⟩ := cd_mul w hd hN
  have uz := save a x y u z ha na an' ax ay xy dn
  exact bpf_young w hs hn hd hN hx hy ya xy dn uz
    ss nn nm sm jj kd cn lp cy kx bc xx iq rg

#print axioms bpf_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
