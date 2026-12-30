import BLjSmall
import BLjLarge
import BLjStrip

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

variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem blj_reduce (w : rw_marked Q e o f M D P)
    (hJ : rc_count Q e o J) (ij : Within Q e o i J)
    (grow : BLjGrow Q e o G p J a) : BLjGrow Q e o G p i a := by
  intro k d x pow ka dx
  obtain ⟨hx,next⟩ := grow k d x pow ka dx
  refine ⟨hx,?_⟩
  intro j b y u kj ja db by' ix
  obtain ⟨v,_,jx⟩ := cd_mul w hJ hx
  exact within_trans w (be_mono w hx ij (aq_comm w ix (cd_axis w hx))
    (aq_comm w jx (cd_axis w hx))) (next j b y v kj ja db by' jx)

/-- One finite exclusion chosen before the layer, exponent and readings. -/
theorem blj_tail (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (hE : rc_count Q e o E) :
    BVOutside Q e o (fun p => ¬ CountDvd Q e o p h ∧
      ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G → Within Q e o i E →
      ∀ α β, IntrinsicSum Q α e β → BLjClear Q e o G p β →
        BLjGrow Q e o G p i α ∧ BLjClear Q e o (BUCoeff Q e o A B h) p α) := by
  have src := (bu_reading w hA hB mask).1
  obtain ⟨hh,⟨r,two,hr,cut⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨J,ij⟩ := plus E e
  have hJ := rc_succ hE ij
  have nJ := roc_live w hE ij
  obtain ⟨l,jj⟩ := plus J J
  obtain ⟨t,ll⟩ := plus l l
  have hl := count_add w hJ hJ jj
  have ht := count_add w hl hl ll
  have nt := aq_live w ((ri_double w two).mpr ll) hr.2.1
    (aq_live w ((ri_double w two).mpr jj) hr.2.1 nJ)
  obtain ⟨d,hd,tt⟩ := cd_mul w ht ht
  obtain ⟨q,hq,ii⟩ := cd_mul w hJ hJ
  obtain ⟨s,qq⟩ := plus q q
  have hs := count_add w hq hq qq
  obtain ⟨b,ds⟩ := plus d s
  have hb := count_add w hd hs ds
  obtain ⟨c,hc,nc,cover⟩ := count_common_multiple w hb
  refine bv_map (bv_join w (bv_keep hh nh) (bv_keep hc nc)) ?_
  rintro p hp ⟨keep,miss⟩
  refine ⟨keep,?_⟩
  intro i G path iE α β αβ pos
  have iJ := within_trans w iE ⟨e,count_one w,ij⟩
  suffices grow : BLjGrow Q e o G p i α from
    ⟨grow,blj_strip w src (bu_start am_refl am_refl) hp path grow⟩
  obtain ⟨D,hD,_,bd⟩ := (bds_bound w (.inl hp.1) hb).resolve_right
    (fun small => miss (cover p hp.1 hp.2.1 small))
  have bp : Within Q e o b p := ⟨D,hD,bd⟩
  obtain ⟨v,fp⟩ := src.1 p hp.1 hp.2.1
  obtain ⟨u,lv,_⟩ := am_total w (cd_axis w hl) v
  have hu := whole_mul w (.inl hl) (src.2.1 p v hp.1 hp.2.1 fp) lv
  rcases bds_bound w hu hp.1 with ⟨a,ha,_,pa⟩|up
  · obtain ⟨z,tv,_⟩ := am_total w (cd_axis w ht) v
    obtain ⟨m,pp⟩ := plus p p
    have pu : Within Q e o p u := ⟨a,ha,pa⟩
    have gap := bds_harmonic_add w pu pu pp (ad_right w (an_group w) ll lv lv tv)
    have iT := within_trans w iJ (within_trans w ⟨J,hJ,jj⟩ ⟨l,hl,ll⟩)
    have clear : BLjClear Q e o G p α :=
      fun _ _ _ pow ka => pos _ _ _ pow (within_trans w ka ⟨e,count_one w,αβ⟩)
    exact blj_reduce w ht iT (blj_large w hA hB mask hp keep fp hr cut path ht nt tt
      (within_trans w ⟨s,hs,ds⟩ bp) tv ⟨m,pp,gap⟩ clear)
  exact blj_reduce w hJ iJ (blj_small w hA hB mask hp keep fp hr cut path hJ iJ jj lv up ii
    ⟨s,hs,qq,within_trans w ⟨d,hd,an_swap w ds⟩ bp⟩ αβ pos)

#print axioms blj_reduce
#print axioms blj_tail
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
