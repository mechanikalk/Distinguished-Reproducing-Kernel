import OPCellPrior

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {G : X → X → Prop} {L W : X}

/-- A scan with positive step uses distinct positions mx+1 in
    increasing order. Their contributions multiply in the same
    grid product even when the returns have a common divisor. -/
theorem op_cell_batch {F : X} (w : rw_marked Q e o f M D P)
    (hf : rc_count Q e o F) (nf : ¬ SameRow Q F o)
    (hm : rc_count Q e o m) (mm : am_mul Q e o m m L)
    (run : OPGridRun Q e o (OPGridDist Q e o m) L G W)
    (prod : OPBatch Q e o F o k v) (fk : am_mul Q e o F k x)
    (xm : Smaller Q e o x m) : CountDvd Q e o v W := by
  refine op_batch_induct prod (fun i a => ∀ x I H s, am_mul Q e o F i x → Smaller Q e o x m →
    OPGridRun Q e o (OPGridDist Q e o m) I H s →
    (∀ b j, am_mul Q e o m x b → IntrinsicSum Q b e j → Smaller Q e o j L →
      Smaller Q e o j I) → CountDvd Q e o a s) ?_ ?_ x L G W fk xm run (fun _ _ _ _ jl => jl)
  · intro i a _ ae x I H s _ _ grid _
    exact ⟨s,(op_cell_prior_cache w hm grid).2.1,am_move w am_one_left (am_rev ae) am_refl am_refl⟩
  intro i j k t c n a y old ih ij fj ok tt ce na x I H s fx xm grid last
  obtain ⟨hi,ha,_⟩ := op_batch_live w hf (rc_null am_refl) old
  have hx := count_mul w hf (rc_succ hi ij) fx
  have nx := aq_live w fx nf (roc_live w hi ij)
  have kt := (rc_add_zero w am_refl).mp (an_swap w ok)
  have tx := am_trans (am_rev kt) (am_congr w fj fx am_refl am_refl)
  obtain ⟨b,r,mx,be,rl,dist⟩ := op_cell_prior_point w hm mm hx nx xm
    (am_move w tt tx tx am_refl) ce
  have hb := count_mul w hm hx mx
  refine op_cell_prior_step w hm grid (rc_succ hb be) (roc_live w hb be)
    (last b r mx be rl) dist ha na ?_
  intro u J v ru prior
  obtain ⟨q,hq,fi⟩ := cd_mul w hf hi
  have qx := ag_distrib w ij fi (am_one_right w (cd_axis w hf)) fx
  have qm := op_limit_strict w hq hm ⟨F,hf,qx⟩ xm
  have nm : ¬ SameRow Q m o := by
    obtain ⟨g,hg,ng,xg⟩ := xm
    exact fun mo => ng (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hg)
      ((ag_rows w am_refl am_refl mo).mp xg)).2
  refine ih q u J v fi qm prior ?_
  intro p l mq pe _
  obtain ⟨g,hg,ng,pg⟩ := op_growth_three_scale w hm nm
    (show Smaller Q e o q x from ⟨F,hf,nf,qx⟩) mq mx
  exact ⟨g,hg,ng,bezout_translate w pg (an_swap w pe)
    (an_swap w ((ag_rows w am_refl am_refl ru).mp be))⟩

#print axioms op_cell_batch
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
