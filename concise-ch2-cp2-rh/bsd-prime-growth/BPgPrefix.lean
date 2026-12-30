import BPgBlock
import BPgCover
import BPgSparse
import BPgAdd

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

/-- Each fresh finite set supplies at least half a prefix, even after
    excluding all previously used primes. Add their contributions
    before taking the next prefix. -/
theorem bpg_prefix (w : rw_marked Q e o f M D P) (hk : rc_count Q e o k) :
    ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    ∃ b, rc_count Q e o b ∧ ∀ n x y z, rc_count Q e o n → Within Q e o b n →
      BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n x →
      am_mul Q e o k n y → IntrinsicSum Q x x z → Within Q e o y z := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  have ho : rc_count Q e o o := rc_null am_refl
  refine rc_induct hk (fun k => ∀ t, rc_count Q e o t → ¬ SameRow Q t o →
    ∃ b, rc_count Q e o b ∧ ∀ n x y z, rc_count Q e o n → Within Q e o b n →
      BOScan Q e o (BODiv Q e o (BPgUnit Q e o t)) o n x →
      am_mul Q e o k n y → IntrinsicSum Q x x z → Within Q e o y z) ?_ ?_
  · intro k ko t _ _
    refine ⟨o,ho,?_⟩
    intro n x y z _ _ read kn xx
    have hx := bsz_div_scan w (fun _ _ _ _ => bsz_div_scan w (bpg_pos w)) read
    exact ⟨z,count_add w hx hx xx,an_swap w
      ((rc_add_zero w ((am_zero w kn).mpr (.inl ko))).mpr am_refl)⟩
  intro k l hk ih kl t ht nt
  obtain ⟨j,two⟩ := plus e e
  obtain ⟨b,u,hb,hu,nu,fresh,small⟩ := bpg_sparse w ht nt two
  obtain ⟨g,hg,tu⟩ := cd_mul w ht hu
  have tg : CountDvd Q e o t g := ⟨u,hu,tu⟩
  have ug : CountDvd Q e o u g := ⟨t,ht,aq_comm w tu (cd_axis w hu)⟩
  obtain ⟨c,hc,large⟩ := ih g hg (fun go => ((am_zero w tu).mp go).elim nt nu)
  obtain ⟨d,bc⟩ := plus b c
  refine ⟨d,count_add w hb hc bc,?_⟩
  intro n x y z hn dn read ln xx
  have old := bpg_unit w hg
  have new := bpg_block w ht hg
  have all := bpg_unit w ht
  have rough := bsp_rough_data w (ba_ones w) hu nu
  obtain ⟨a,sa⟩ := bo_exists w (bo_repeat_data w old) ho hn
  obtain ⟨r,sr⟩ := bo_exists w (bo_repeat_data w new) ho hn
  obtain ⟨s,ss⟩ := bo_exists w rough ho hn
  obtain ⟨m,_,kn⟩ := cd_mul w hk hn
  obtain ⟨v,js,_⟩ := am_total w (cd_axis w (rc_succ (count_one w) two)) s
  obtain ⟨p,aa⟩ := plus a a
  obtain ⟨q,rr⟩ := plus r r
  have mp := large n a m p hn (within_trans w ⟨b,hb,an_swap w bc⟩ dn) sa kn aa
  have vn := small n s v hn (within_trans w ⟨c,hc,bc⟩ dn) ss js
  have nq := bpg_cover w (bo_repeat_data w new) rough (bpg_hit w ht hg ug fresh)
    hn sr ss two js vn rr
  have ar := bpg_scan_add w (bo_repeat_data w old) (bo_repeat_data w new)
    (bo_repeat_data w all) (bpg_div_add w old new all (bpg_split w ht hg tg))
      n a r x hn sa sr read
  exact bds_harmonic_add w mp nq (ad_right w grp kl kn am_one_left ln)
    (bp_grid w ar ar xx aa rr)

#print axioms bpg_prefix
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
