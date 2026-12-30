import BYfCharge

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

/-- No nonunit spacing through the covered prefix can contribute. -/
theorem byf_blank (w : rw_marked Q e o f M D P)
    (cover : BACovers Q e o t h) (it : Within Q e o i t)
    (rest : BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o i u) :
    SameRow Q u o := by
  refine rest (fun m a => Within Q e o m t → SameRow Q a o) (fun _ _ _ ao _ => ao) ?_ it
  intro a b x y ha ih ab step bt
  have hb := rc_succ ha ab
  have nb := roc_live w ha ab
  have xo := ih (within_trans w ⟨e,count_one w,ab⟩ bt)
  obtain ⟨_,s,term,xs⟩ := step.resolve_right (fun no => no.1 (cd_zero w hb am_refl))
  have so : SameRow Q s o := by
    rcases term with ⟨_,so⟩|⟨ne,v,z,entry,_,vz⟩
    · exact so
    rcases entry with ⟨_,vo⟩|⟨keep,_⟩
    · exact (am_zero w vz).mpr (.inl vo)
    obtain ⟨p,hp,pb⟩ := count_prime_factor w hb nb ne
    exact (keep p hp pb (cd_trans w pb (cover b hb nb bt))).elim
  exact am_trans (am_rev ((rc_add_zero w so).mp xs)) xo

/-- At a prefix ending m, either 2pm ≤ n and the next comparison
    already applies to the whole prefix, or the last spacing is in
    this band. Only in the second case do we add a charge. -/
theorem byf_scan (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hc : rc_count Q e o c) (hr : rc_count Q e o r)
    (two : IntrinsicSum Q e e δ) (pow : rpow_at Q e o δ ι p)
    (jl : IntrinsicSum Q ι δ φ) (lu : IntrinsicSum Q φ e υ)
    (pp : IntrinsicSum Q p p β) (lk : am_mul Q e o φ k ξ)
    (ug' : am_mul Q e o υ ξ θ) (cp : am_mul Q e o c p η)
    (hn : rc_count Q e o n) (cover : BACovers Q e o r h) (th : CountDvd Q e o t h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hh : rc_count Q e o h) (nh : ¬ SameRow Q h o)
    (cn : am_mul Q e o η n l) (hs : rc_count Q e o s)
    (next : ∀ m a b x, rc_count Q e o m → ¬ SameRow Q m o →
      am_mul Q e o m β b → Within Q e o b n →
      BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o m a →
      am_mul Q e o θ a x → BYfHigh Q e o F r n k c ∨ Within Q e o x s)
    (hi : rc_count Q e o i) (ip : am_mul Q e o i p α) (an' : Within Q e o α n)
    (rest : BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o i u)
    (cnt : BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o i v)
    (ku : am_mul Q e o θ u x) (lv : am_mul Q e o l v y)
    (sy : IntrinsicSum Q s y z) : BYfHigh Q e o F r n k c ∨ Within Q e o x z := by
  have hd := rc_succ (count_one w) two
  have hp := bmo_count w hd pow
  have hl := count_mul w (count_mul w hc hp cp) hn cn
  have rough := bsp_rough_data w (ba_ones w) ht nt
  have src := bl_rest_data w data (bsp_rough_data w (ba_ones w) hh nh) hn
  refine rc_induct hi (fun m => ∀ d a b x y z, am_mul Q e o m p d → Within Q e o d n →
    BOScan Q e o (BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n) o m a →
    BOScan Q e o (BSpRough Q e o t (BAOnes Q e)) o m b →
    am_mul Q e o θ a x → am_mul Q e o l b y → IntrinsicSum Q s y z →
    BYfHigh Q e o F r n k c ∨ Within Q e o x z) ?_ ?_ α u v x y z ip an' rest cnt ku lv sy
  · intro m mo d a b x y z _ _ left right ka lb sy
    have xo := (am_zero w ka).mpr (.inr (bk_empty w mo left))
    exact .inr ⟨z,count_add w hs (count_mul w hl (bmo_hits w right).1 lb) sy,
      an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  intro i m hi prev im d a b x y z mp dn left right ka lb sy
  have hm := rc_succ hi im
  have nm := roc_live w hi im
  obtain ⟨g,hg,mb⟩ := cd_mul w hm (count_add w hp hp pp)
  rcases bds_bound w (.inl hg) hn with ⟨v,hv,_,nv⟩|gn
  · obtain ⟨a',old⟩ := bo_exists w src (rc_null am_refl) hi
    obtain ⟨b',less⟩ := bo_exists w rough (rc_null am_refl) hi
    obtain ⟨u,term⟩ := src.1 m hm nm
    obtain ⟨v',entry⟩ := rough.1 m hm nm
    obtain ⟨x',ka',_⟩ := am_total w (ad_axis w ka) a'
    obtain ⟨y',lb',_⟩ := am_total w (ad_axis w lb) b'
    obtain ⟨z',sy'⟩ := (an_group w).reversible.toProbeSum.total s y'
    obtain ⟨d',_,ip'⟩ := cd_mul w hi hp
    have dd := be_mono w hp ⟨e,count_one w,im⟩ (aq_comm w ip' (cd_axis w hp)) (aq_comm w mp (cd_axis w hp))
    rcases prev d' a' b' x' y' z' ip' (within_trans w dd dn) old less ka' lb' sy' with high|xz
    · exact .inl high
    obtain ⟨U₀,tu,_⟩ := am_total w (ad_axis w ka) u
    obtain ⟨V₀,tv,_⟩ := am_total w (ad_axis w lb) v'
    rcases byf_charge w data hk hc hr two pow jl lu pp lk ug' cp hn cover th mp dn mb
        ⟨v,hv,nv⟩ hm nm term entry cn tu tv with high|uv
    · exact .inl high
    exact .inr (bds_harmonic_add w xz uv (ag_distrib w (bk_next w src hi im old term left) ka' tu ka)
      (defect_assoc w sy' (ag_distrib w (bk_next w rough hi im less entry right) lb' tv lb) sy))
  rcases next m a g x hm nm mb gn left ka with high|xs
  · exact .inl high
  exact .inr (within_trans w xs ⟨y,count_mul w hl (bmo_hits w right).1 lb,sy⟩)

#print axioms byf_blank
#print axioms byf_scan
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
