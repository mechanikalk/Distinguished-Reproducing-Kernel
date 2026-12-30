import BPfAverage
import BPfSaving
import BPfMask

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

/-- The only exclusion in the measured sum is the original mask.
    The constant is fixed before the common endpoint is chosen. -/
theorem bpf_prefix (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    ∃ k, rc_count Q e o k ∧ ¬ SameRow Q k o ∧
    ∀ n s y b l u v, rc_count Q e o n →
      BOScan Q e o (BODiv Q e o (BPgUnit Q e o h)) o n s →
      BOScan Q e o (BSmSize Q e o G) o n y →
      am_mul Q e o n n b → am_mul Q e o n b l →
      am_mul Q e o s y u → am_mul Q e o k l v → Within Q e o u v := by
  have hh := ((bu_mask w hA hB).2 h mask).1
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨c,d,t,hc,nc,hd,_,ht,nt,linear,save⟩ := bpf_saving w hA hB mask nh path
  obtain ⟨r,dt⟩ := plus d t
  have hr := count_add w hd ht dt
  have point := bpf_mask w hc hd ht nt dt linear save hh
  obtain ⟨j,rj⟩ := plus r e
  have hj := rc_succ hr rj
  obtain ⟨a,jj⟩ := plus j j
  have ha := count_add w hj hj jj
  have na := fun ao => roc_live w hr rj (ro_proper w (roc_nonnegative w hj)
    (roc_nonnegative w hj) ((ag_rows w am_refl am_refl ao).mp jj)).1
  obtain ⟨k,hk,ac⟩ := cd_mul w ha hc
  refine ⟨k,hk,aq_live w ac na nc,?_⟩
  intro n s y b l u v hn full read nn nb sy kl
  obtain ⟨x,hx,cn⟩ := cd_mul w hc hn
  obtain ⟨m,hm,nx⟩ := cd_mul w hn hx
  obtain ⟨p,_,nm⟩ := cd_mul w hn hm
  have cb := packet_commute w nn cn nx
  have cl := packet_commute w nb cb nm
  refine bpf_average w hx hh hr hn (fun _ _ _ _ hit => hit.1) ?_ ?_ full read nx nm rj jj
    (bhc_assoc w ac cl kl) sy
  · intro z l hz nz zn obs
    obtain ⟨g,_,cz⟩ := cd_mul w hc hz
    exact within_trans w (bpf_linear w linear z l g hz nz obs cz).2 (be_mono w hc zn cz cn)
  intro z l y u v hz nz zn obs size ly rx
  obtain ⟨g,hg,cz⟩ := cd_mul w hc hz
  obtain ⟨i,_,rg⟩ := cd_mul w hr hg
  exact within_trans w (point z l y u g i hz nz obs size ly cz rg)
    (be_mono w hr (be_mono w hc zn cz cn) rg rx)

/-- The first signed scan appears before taking the magnitude. -/
theorem bpf_first (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hn : rc_count Q e o n)
    (obs : BSmSize Q e o (BOScan Q e o G o) n x)
    (read : BOScan Q e o (BSmSize Q e o G) o n y) : Within Q e o x y := by
  refine bk_upper w (bsm_charge w (count_one w) obs am_one_left ?_)
  intro z r scan er
  obtain ⟨b,size,box⟩ := bsm_size w data scan
  have by' := (bsz_flat_mono w (bmag_size_data w data) (fun _ _ _ _ hit => hit.1)
    hn hn (bo_inside w) size read).2
  exact be_extent w by' (bo_box w (am_congr w am_one_left er am_refl am_refl) box)

#print axioms bpf_prefix
#print axioms bpf_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
