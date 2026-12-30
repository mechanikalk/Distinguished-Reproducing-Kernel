import BWsPrefix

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

/-- A cleared prime-power contribution of at least 1/p.
    The signed row R, including any fixed restriction, is unchanged. -/
def BWsHit (Q : X → X → Prop) (e o : X) (R : X → X → Prop) (p : X) : Prop :=
  ∃ n l v y, rc_count Q e o n ∧ rc_count Q e o l ∧ ¬ SameRow Q l o ∧
    BACovers Q e o n l ∧ BOScan Q e o (BACharge Q e o (BNpOnly Q e o R) l) o n v ∧
    am_mul Q e o p v y ∧ Within Q e o l y

/-- Unless the required charge occurs at a prefix, the signed
    reciprocal mean through 2m dominates m times the absolute
    reciprocal prefix through m, up to a factor of four. -/
theorem bws_lower (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (one : F e e) (fac : BBFactors Q e o F)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o)
    (hm : rc_count Q e o m) (mn : IntrinsicSum Q m m n)
    (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o) (cover : BACovers Q e o n l)
    (two : IntrinsicSum Q e e p) (four : IntrinsicSum Q p p q)
    (size : BOScan Q e o (BNpPart Q e o (BSmSize Q e o (BSpRough Q e o t F)) l) o m b)
    (hu : rc_count Q e o u) (ub : Within Q e o u b)
    (mean : BOTotal Q e o (BSpSlice Q e o (BSpRough Q e o t F) l) n a)
    (mu : am_mul Q e o m u r) (qa : am_mul Q e o q a y) :
    BWsHit Q e o (BSpRough Q e o t F) p ∨ (rc_count Q e o a ∧ Within Q e o r y) := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have hp := rc_succ (count_one w) two
  have hq := count_add w hp hp four
  have hr := count_mul w hm hu mu
  have src := bnp_part w (bmag_size_data w (bsp_rough_data w data ht nt)) hl
  suffices run : BWsHit Q e o (BSpRough Q e o t F) p ∨
      (rc_count Q e o a ∧ ∀ x v z, am_mul Q e o n u x → am_mul Q e o q a v →
        IntrinsicSum Q r v z → Within Q e o x z) by
    rcases run with hit|⟨ha,le⟩
    · exact .inl hit
    obtain ⟨x,_,nu⟩ := cd_mul w (count_add w hm hm mn) hu
    obtain ⟨z,ry⟩ := plus r y
    exact .inr ⟨ha,be_skip w (ad_right w grp mn mu mu nu) (an_swap w ry) (le x y z nu qa ry)⟩
  refine mean (fun j d => Within Q e o j n →
      BWsHit Q e o (BSpRough Q e o t F) p ∨
        (rc_count Q e o d ∧ ∀ x v z, am_mul Q e o j u x → am_mul Q e o q d v →
          IntrinsicSum Q r v z → Within Q e o x z)) ?_ ?_ (bo_inside w)
  · intro j d jo do' _
    refine .inr ⟨rc_null do',?_⟩
    intro x v z ju qd rv
    have xo := (am_zero w ju).mpr (.inl jo)
    exact ⟨z,count_add w hr (count_mul w hq (rc_null do') qd) rv,
      an_swap w ((rc_add_zero w xo).mpr am_refl)⟩
  intro i j d g hi ih ij step jn
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  rcases ih (within_trans w ⟨e,count_one w,ij⟩ jn) with hit|⟨hd,old⟩
  · exact .inl hit
  obtain ⟨_,s,first,ds⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨v,last⟩ := bo_exists w src (rc_null am_refl) hj
  obtain ⟨z,qs,_⟩ := am_total w (cd_axis w hq) s
  have all : BACovers Q e o j l := fun _ hᵢ nᵢ lim =>
    cover _ hᵢ nᵢ (within_trans w lim jn)
  rcases bws_prefix w data one fac ht nt hj nj hl nl all first last two four qs with
      ⟨c,y',cost,pc,ly⟩|⟨hs,vz⟩
  · exact .inl ⟨j,l,c,y',hj,hl,nl,all,cost,pc,ly⟩
  have hg := count_add w hd hs ds
  refine .inr ⟨hg,?_⟩
  intro x y' a' ju qg ry
  rcases bsp_compare w hm (.inl hj) with mj|⟨c,hc,_,jc⟩
  · obtain ⟨x',_,iu⟩ := cd_mul w hi hu
    obtain ⟨v',_,qd⟩ := cd_mul w hq hd
    obtain ⟨b',rv⟩ := plus r v'
    have bv := (bsz_flat_mono w src (fun _ _ _ _ => bnp_count w) hm hj mj size last).2
    have vy := ag_distrib w ds qd qs qg
    have bz := an_swap w (az_rotate w (an_swap w vy) (an_swap w rv) (an_swap w ry))
    exact bds_harmonic_add w (old x' v' b' iu qd rv)
      (within_trans w ub (within_trans w bv vz)) (ad_right w grp ij iu am_one_left ju) bz
  exact within_trans w (be_mono w hu ⟨c,hc,jc⟩ (aq_comm w ju (cd_axis w hu))
    (aq_comm w mu (cd_axis w hu))) ⟨y',count_mul w hq hg qg,ry⟩

#print axioms BWsHit
#print axioms bws_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
