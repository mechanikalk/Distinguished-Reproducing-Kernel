import BYwPack
import BYwLengths
import BYwStride
import BYwStretch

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The magnitude scan grows at least linearly, and its total at
    least quadratically, at every sufficiently late index of every
    layer. Both conclusions survive any fixed finite prime exclusion. -/
theorem byw_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (nh : ¬ SameRow Q h o) (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) :
    BYqTail Q e o G ∧ BYqTail Q e o (BSpRough Q e o t G) := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have src := (bu_reading w hA hB mask).1
  have hi := (bo_layer w src path).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,two⟩ := plus e e
  have hb := rc_succ (count_one w) two
  obtain ⟨c,hc,four⟩ := cd_mul w hb hb
  obtain ⟨q,_,hq,_,keep,qt,bq⟩ := bv_witness w
    (bv_join w (bv_keep hh nh) (bv_join w (bv_keep ht nt) (bce_after w hb)))
  have init := byp_band w hA hB hh hq keep two bq
  obtain ⟨g,hg,_,bg⟩ := bq
  have pair := path (fun _ H => BOData Q e o H ∧ BYpBand Q e o q H)
    (fun _ _ => ⟨src,init⟩)
    (fun _ _ _ prev _ => ⟨bo_repeat_data w prev.1,byp_lift w prev.1 hq two ⟨g,hg,bg⟩ prev.2⟩)
  obtain ⟨l,hl,nl,base⟩ := byq_base w hq pair.1 (bk_unit w (bu_start am_refl am_refl) path) pair.2
  obtain ⟨d,hd,cl⟩ := cd_mul w hc hl
  have nb := ri_two_live w two
  have nd := aq_live w cl (aq_live w four nb nb) nl
  obtain ⟨α,hα,ii⟩ := cd_mul w hi hi
  obtain ⟨β,ai⟩ := plus α i
  obtain ⟨k,be⟩ := plus β e
  have hk := rc_succ (count_add w hα hi ai) be
  obtain ⟨J,hJ,_,lengths⟩ := byw_lengths w hk two four
  obtain ⟨s,hs,ns,ds,ts,clear⟩ := byw_stride w ht nt hh nh hq.1 hq.2.1 hJ hd nd
  obtain ⟨C,hC,nC,cheap⟩ := lengths s hs ns
  have both : ∀ j a v r u n y, rc_count Q e o j → ¬ SameRow Q j o →
      am_mul Q e o j j a → am_mul Q e o a a v → am_mul Q e o C v r →
      am_mul Q e o s r u → am_mul Q e o u u n → am_mul Q e o r r y →
      (∀ x z, BOScan Q e o (BSmSize Q e o G) o n x → IntrinsicSum Q x x z → Within Q e o y z) ∧
      (∀ x z, BOScan Q e o (BSmSize Q e o (BSpRough Q e o t G)) o n x →
        IntrinsicSum Q x x z → Within Q e o y z) := by
    intro j a v r u n y hj nj jj aa Cv sr uu rr
    have ha := count_mul w hj hj jj
    have hr := count_mul w hC (count_mul w ha ha aa) Cv
    have hu := count_mul w hs hr sr
    obtain ⟨E,hE,nE,all⟩ := count_common_multiple w hu
    obtain ⟨L,_,lE⟩ := cd_mul w hl hE
    have data := byw_line_data w hJ hk hE hu hs
    obtain ⟨z,read⟩ := bo_exists w data (rc_null am_refl) hr
    have hz := (bsz_flat_mono w data (fun _ _ _ _ line => byw_line_count w hJ hk hE hs line)
      hr hr (bo_inside w) read read).1
    obtain ⟨δ,_,cz⟩ := cd_mul w hc hz
    obtain ⟨x,_,Er⟩ := cd_mul w hE hr
    obtain ⟨p,_,br⟩ := cd_mul w hb hr
    refine byw_pack w pair.1 hq ht nt qt hs ns ts hr hE nE sr rr (count_mul w hu hu uu)
      hJ hk two four Er br read cz (cheap j a v r u E z x δ hj nj jj aa Cv sr hE read Er cz) ?_
    intro m f' z' hm nm mu ok debt ff ze
    refine byw_extend w two four hl nl hE nE cl lE hs ds hr sr uu hm nm mu
      (byw_debt_count w hJ hk hE hm debt) ff ze ?_
    intro r' hr' nr' add
    exact byw_blocks w hA hB mask path hq.1 ii ai be hJ hk hE hu hl lE base
      (clear u E hu all) hm nm mu ok debt hr' nr' add (bo_inside w)
  exact ⟨byw_stretch w pair.1 hs ns hC nC
    (fun _ _ _ _ _ _ _ x z hj nj jj aa Cv sr uu rr =>
      (both _ _ _ _ _ _ _ hj nj jj aa Cv sr uu rr).1 x z),
    byw_stretch w (bsp_rough_data w pair.1 ht nt) hs ns hC nC
      (fun _ _ _ _ _ _ _ x z hj nj jj aa Cv sr uu rr =>
        (both _ _ _ _ _ _ _ hj nj jj aa Cv sr uu rr).2 x z)⟩

#print axioms byw_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
