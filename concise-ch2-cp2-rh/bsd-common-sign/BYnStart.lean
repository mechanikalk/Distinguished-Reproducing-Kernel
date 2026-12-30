import BYnPeak
import BYnLocal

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

/-- The sign witness is taken between the requested start and the
    observed endpoint. It is independent of all subsequent deletions. -/
def BYnFound (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) (i t a l b m : X) : Prop :=
  ∃ n, rc_count Q e o n ∧ ¬ SameRow Q n o ∧ Within Q e o b n ∧ Within Q e o n m ∧
    BYnPeak Q e o F G i t a l n

theorem byn_zero (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    Within Q e o o n := ⟨n,hn,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩

/-- First bound the whole observed prefix or return a common sign.
    The cap can depend on b. It is chosen before the prefix length
    and before the lower limit on the number of prime factors. -/
theorem byn_start (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (sk : am_mul Q e o s k v) (vv : IntrinsicSum Q v v l)
    (hb : rc_count Q e o b) :
    ∃ r, rc_count Q e o r ∧ ∀ R, rc_count Q e o R → ¬ SameRow Q R o → Within Q e o r R →
      ∀ a m, rc_count Q e o m → BYnBand Q e o G k R o m ∨
        BYnFound Q e o (BUCoeff Q e o A B h) G i t a l b m := by
  have src := bu_data w (bu_law w hA hB hh)
  obtain ⟨hi,data⟩ := bo_layer w src path
  have hs := rc_succ hd ds
  have ns := roc_live w hd ds
  have grp := an_group w
  obtain ⟨p,ss⟩ := grp.reversible.toProbeSum.total s s
  have hp := count_add w hs hs ss
  have np := (ro_rise w (roc_nonnegative w hs) ⟨roc_nonnegative w hs,ns⟩ ss).2
  obtain ⟨l',_,pk⟩ := cd_mul w hp hk
  have pl := am_move w pk am_refl am_refl (grp.single (ad_right w grp ss sk sk pk) vv)
  obtain ⟨g,hg,control⟩ := bym_control w hi hp np
  obtain ⟨c,hc,after⟩ := bb_middle_after w hb hg
  obtain ⟨r,hr,early⟩ := be_prefix w data hk hc
  refine ⟨r,hr,?_⟩
  intro R hR nR rR a m hm
  refine byn_scan w data (rc_null am_refl) hm ?_
  intro f' n x hf fn' _ nm prev obs
  have hn := rc_succ hf fn'
  have nn := roc_live w hf fn'
  obtain ⟨q,hq,nc|cn⟩ := rc_distance w hn hc
  · exact .inl (be_more w hn rR (early n x hn nn ⟨q,hq,nc⟩ obs))
  obtain ⟨bn,gn,_⟩ := after n ⟨q,hq,cn⟩
  obtain ⟨D',hD,dR⟩ := cd_mul w hd hR
  obtain ⟨S',_,sR⟩ := cd_mul w hs hR
  have add := ad_right w grp ds dR am_one_left sR
  have err : ∀ z, BYmError Q e o G i n z → BEBox Q e o l R n z := by
    intro z error
    refine control G data n k R l z hn nn gn hk hR pl ?_ error
    rintro j y hj nj ⟨u,hu,nu,ju⟩ read
    obtain ⟨u',hu',ue⟩ := (rc_cases hu).resolve_left nu
    obtain ⟨z',ju'⟩ := grp.reversible.toProbeSum.total j u'
    have le := be_skip w (defect_assoc w ju' ue ju) fn' (bo_inside w)
    exact prev j y hj nj (byn_zero w hj) (within_trans w ⟨u',hu',ju'⟩ le) read
  have parts : ∀ j u H z, BRcProduct Q e o t j u → ¬ SameRow Q j o → Within Q e o u n →
      BYnRange Q e o a j u n →
      BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H →
      BOTotal Q e o H n z → BEBox Q e o v D' n z := by
    intro j u H z prod nj un _ part read
    refine byn_local w hA hB hh hd nd ds gap path hk hR (rc_null am_refl) sk dR hf fn'
      ?_ prod nj un (brc_late w hn ?_) part read
    · intro j' y hj jf _ line
      rcases hs_row_cases w j' o with jo|nj'
      · exact be_blank w hk hR jo line
      exact prev j' y hj nj' (byn_zero w hj) jf line
    intro j' y _ yo
    exact ⟨n,hn,an_swap w ((rc_add_zero w ((am_zero w yo).mpr (.inr am_refl))).mpr am_refl)⟩
  rcases byn_peak w src path hs ns hk hR hR nR hD sk vv sR add (bo_inside w)
      hn nn obs err parts with ok|found
  · exact .inl ok
  exact .inr ⟨n,hn,nn,bn,nm,found⟩

#print axioms BYnFound
#print axioms byn_zero
#print axioms byn_start
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
