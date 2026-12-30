import BYnStart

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

/-- A bound through m handles every intersection with sufficiently
    many prime occurrences at every n ≤ m. This does not assume a
    bound on any endpoint beyond m. -/
theorem byn_long (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o) (ds : IntrinsicSum Q d e s)
    (gap : BRcGap Q e o A B h d s t)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G)
    (hk : rc_count Q e o k) (sk : am_mul Q e o s k v)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o)
    (rs : am_mul Q e o r s g) (dg : am_mul Q e o d g a)
    (bound : BYnBand Q e o G k r o m) (prod : BRcProduct Q e o t j u)
    (aj : Within Q e o a j)
    (part : BORepeat Q e o (BFsKeep Q o (CountDvd Q e o u) (BUCoeff Q e o A B h)) i H)
    (hn : rc_count Q e o n) (nm : Within Q e o n m)
    (read : BOTotal Q e o H n z) : BEBox Q e o v e n z := by
  obtain ⟨_,hu,nu⟩ := brc_data w prod
  obtain ⟨c,_,un⟩ := cd_mul w hu hn
  have nc := be_mono w hn (be_pos w hu nu) (am_one_right w (cd_axis w hn))
    (aq_comm w un (cd_axis w hn))
  have hv := count_mul w (rc_succ hd ds) hk sk
  obtain ⟨q,_,rv⟩ := cd_mul w hr hv
  have out := (bo_layer w (bfs_keep w (bu_data w (bu_law w hA hB hh)) (bic_test w hu)) part).2
  refine be_reduce w hr nr hv (count_one w) hn (bo_signed w (bo_sum_data w out) read) rv
    (am_one_right w (cd_axis w hr)) (brc_length w hA hB hh hd nd ds gap path hk hr hn ?_
      prod (count_mul w hr (rc_succ hd ds) rs) (am_compose w rs sk rv) dg aj un part hn nc read)
  intro j y hj jn hit
  rcases hs_row_cases w j o with jo|nj
  · exact be_blank w hk hr jo hit
  exact bound j y hj nj (byn_zero w hj) (within_trans w jn nm) hit

/-- The allowance for all outer-prime changes has the same cutoff
    for every finite prefix obeying the initial bound. -/
theorem byn_error (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o)
    (hk : rc_count Q e o k) (sk : am_mul Q e o s k v) (vv : IntrinsicSum Q v v l)
    (hr : rc_count Q e o r) (nr : ¬ SameRow Q r o) :
    ∃ b, rc_count Q e o b ∧ ∀ m n z, BYnBand Q e o G k r o m →
      rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n → Within Q e o n m →
      BYmError Q e o G i n z → BEBox Q e o l e n z := by
  have grp := an_group w
  obtain ⟨p,ss⟩ := grp.reversible.toProbeSum.total s s
  have hp := count_add w hs hs ss
  have np := (ro_rise w (roc_nonnegative w hs) ⟨roc_nonnegative w hs,ns⟩ ss).2
  obtain ⟨l',_,pk⟩ := cd_mul w hp hk
  have pl := am_move w pk am_refl am_refl (grp.single (ad_right w grp ss sk sk pk) vv)
  obtain ⟨g,hg,rp⟩ := cd_mul w hr hp
  obtain ⟨b,hb,late⟩ := bym_control w hi hg (aq_live w rp nr np)
  refine ⟨b,hb,?_⟩
  intro m n z bound hn nn bn nm err
  have hv := count_mul w hs hk sk
  have hl := count_add w hv hv vv
  obtain ⟨q,_,rl⟩ := cd_mul w hr hl
  refine be_reduce w hr nr hl (count_one w) hn (bym_whole w err) rl
    (am_one_right w (cd_axis w hr)) (late G data n k r q z hn nn bn hk hr
      (am_compose w rp pl rl) ?_ err)
  rintro j x hj nj ⟨a,ha,_,ja⟩
  exact bound j x hj nj (byn_zero w hj) (within_trans w ⟨a,ha,ja⟩ nm)

#print axioms byn_long
#print axioms byn_error
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
