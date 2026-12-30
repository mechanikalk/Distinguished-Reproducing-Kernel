import BPfMultiples
import BPfFloor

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

/-- At p, let m be the number of multiples. With S the original
    count through n, n times the sum on this column is at most
    S + (n + S)m. The allowance S covers the incomplete last block. -/
theorem bpf_column (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n s)
    (ns : IntrinsicSum Q n s l)
    (line : BOScan Q e o (BPfCell Q e o t p) o n v)
    (term : BPfTerm Q e o t n p m)
    (nv : am_mul Q e o n v u) (lm : am_mul Q e o l m y)
    (sy : IntrinsicSum Q s y z) : Within Q e o u z := by
  have hs := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) full
  rcases term with ⟨hit,r,div⟩|⟨miss,mo⟩
  · have plus := (an_group w).reversible.toProbeSum.total
    obtain ⟨b,i,other,read⟩ := bpf_multiples w ht hn hit line
    have mb := (residue_unique w hit.1.1 div other).1
    have hb := other.1
    obtain ⟨a,small⟩ := bo_exists w (bo_repeat_data w (bpg_unit w ht)) (rc_null am_refl) hb
    have ha := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) small
    obtain ⟨k,ba⟩ := plus b a
    obtain ⟨j,bj⟩ := plus b e
    obtain ⟨x,_,na⟩ := cd_mul w hn ha
    obtain ⟨c,_,js⟩ := cd_mul w (rc_succ hb bj) hs
    obtain ⟨d,_,nb⟩ := cd_mul w hn hb
    obtain ⟨g,_,sb⟩ := cd_mul w hs hb
    obtain ⟨h,_,nk⟩ := cd_mul w hn (count_add w hb ha ba)
    have xc := bpf_floor w ht hn hit.1.1 hit.1.2.1 other small full na bj js
    have dg := ad_right w (an_group w) ns nb sb (am_move w lm am_refl mb am_refl)
    have gs := ad_right w (an_group w) bj (aq_comm w sb (cd_axis w hb)) am_one_left js
    exact within_trans w (be_mono w hn (bpf_line w ht hit read small ba) nv nk)
      (bds_harmonic_add w (bo_inside w) xc (ag_distrib w ba nb na nk)
        (az_rotate w dg gs (an_swap w sy)))
  have vo : SameRow Q v o := by
    refine bk_zero w ?_ line
    rintro _ _ _ _ ⟨_,_,_,⟨_,_,pp,_,mul⟩,prod⟩
    exact (am_zero w prod).mpr (.inr ((am_zero w mul).mpr
      (.inl (pp.resolve_left (fun yes => miss yes.1)).2)))
  have sz := (rc_add_zero w ((am_zero w lm).mpr (.inr mo))).mp sy
  exact ⟨s,hs,an_swap w ((rc_add_zero w ((am_zero w nv).mpr (.inr vo))).mpr sz)⟩

/-- Count ordered pairs of eligible prime divisors at each index.
    The diagonal is included. With S = ∑ X and q = ∑ X² we obtain
    n q ≤ (n + S) S + S n for every n, including zero. -/
theorem bpf_moment (w : rw_marked Q e o f M D P)
    (ht : rc_count Q e o t) (hn : rc_count Q e o n)
    (full : BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n s)
    (scan : BOScan Q e o (BPfTimes Q e o (BODiv Q e o (BPgUnit Q e o t))
      (BODiv Q e o (BPgUnit Q e o t))) o n q)
    (ns : IntrinsicSum Q n s l) (ls : am_mul Q e o l s b)
    (sn : am_mul Q e o s n x) (bx : IntrinsicSum Q b x y)
    (nq : am_mul Q e o n q z) : Within Q e o z y := by
  have hs := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) full
  have hl := count_add w hn hs ns
  obtain ⟨u,nu,left⟩ := bmd_slice_scan w hn (bpf_square w ht hn scan)
  obtain ⟨v,lv,right⟩ := bmd_slice_scan w hl (bpf_turn w ht hn full)
  refine bpf_allow w (bmd_slice_data w (bpf_term_data w ht hn) hl) hs ?_
    (ba_fold_move w left (am_congr w nu nq am_refl am_refl))
    (ba_fold_move w right (am_congr w lv ls am_refl am_refl)) sn (an_swap w bx)
  rintro p a c d _ _ _ ⟨r,line,nr⟩ ⟨m,term,lm⟩ sc
  exact bpf_column w ht hn full ns line term nr lm sc

#print axioms bpf_column
#print axioms bpf_moment
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
