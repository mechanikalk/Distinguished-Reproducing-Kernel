import BBFold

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- Split off one complete prime power, permitting the zeroth power. -/
def BBFactors (Q : X → X → Prop) (e o : X) (F : X → X → Prop) : Prop :=
  ∀ p k d m n x y z, CountPrime Q e o p → rpow_at Q e o p k d →
    rc_count Q e o m → ¬ CountDvd Q e o p m → am_mul Q e o d m n →
    F d x → F m y → F n z → am_mul Q e o x y z

/-- Scaling the weights on proper divisors scales the entire earlier scan.
    A spacing which misses contributes zero on both sides. -/
theorem bb_before (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o H)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (rz : Aligned Q e z)
    (scale : ∀ i x y, rc_count Q e o i → ¬ SameRow Q i o → Smaller Q e o i n →
      CountDvd Q e o i n → G i x → H i y → am_mul Q e o z x y)
    (an' : IntrinsicSum Q a e n)
    (left : BOScan Q e o (fun m v => BLTerm Q e o F G m n v) o a u)
    (right : BOScan Q e o (fun m v => BLTerm Q e o F H m n v) o a v) :
    am_mul Q e o z u v := by
  have obs := bl_cols w data out hn nn
  let T' := fun i v => BLTerm Q e o F H i n v
  refine left (fun i x => ∀ y, Within Q e o i a → BOScan Q e o T' o i y →
    am_mul Q e o z x y) ?_ ?_ v (bo_inside w) right
  · intro i x io xo y _ read
    exact am_move w (am_zero_right w rz) am_refl (am_rev xo) (am_rev (bk_empty w io read))
  intro i j x y hi ih ij step b ja read
  have hj := rc_succ hi ij
  have nj := roc_live w hi ij
  obtain ⟨_,t,⟨c,d,gc,atD,cd⟩,xt⟩ := step.resolve_right (fun no => no.1 (cd_zero w hj am_refl))
  obtain ⟨l,⟨s,r,hs,atR,sr⟩⟩ := obs.1 j hj nj
  have dr := (bk_column w data hn nn).2.2 j j d r hj nj am_refl atD atR
  have tl : am_mul Q e o z t l := by
    rcases atD with ⟨q,hq,jq,_⟩|⟨_,do'⟩
    · exact bhc_assoc w (scale j c s hj nj (bl_before w ja an') ⟨q,hq,jq⟩ gc hs)
        (am_move w cd am_refl dr am_refl) sr
    exact am_move w (am_zero_right w rz) am_refl (am_rev ((am_zero w cd).mpr (.inr do')))
      (am_rev ((am_zero w sr).mpr (.inr (am_trans (am_rev dr) do'))))
  obtain ⟨k,prev⟩ := bo_exists w obs (rc_null am_refl) hi
  obtain ⟨t',zy,_⟩ := am_total w rz y
  have kl := ag_distrib w xt (ih k (within_trans w ⟨e,count_one w,ij⟩ ja) prev) tl zy
  exact am_move w zy am_refl am_refl ((an_group w).single kl
    (bk_next w obs hi ij prev ⟨s,r,hs,atR,sr⟩ read))

/-- If two scans are proportional at every input missed by p, then
    their last weights are proportional there. No division by a weight. -/
theorem bb_cancel (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (unit : F e e) (src : BOData Q e o G)
    (out : BOData Q e o H) (hp : CountPrime Q e o p) (rz : Aligned Q e z)
    (rule : ∀ n u v, rc_count Q e o n → ¬ CountDvd Q e o p n →
      BBFold Q e o F G n u → BBFold Q e o F H n v → am_mul Q e o z u v)
    (hn : rc_count Q e o n) (pn : ¬ CountDvd Q e o p n)
    (nx : G n x) (ny : H n y) : am_mul Q e o z x y := by
  refine row_count_descent w (fun i => ∀ x y, ¬ CountDvd Q e o p i →
    G i x → H i y → am_mul Q e o z x y) ?_ hn x y pn nx ny
  intro i hi ih r t pi' gr ht
  have ni := fun io => pi' (cd_zero w hp.1 io)
  obtain ⟨a,ha,ai⟩ := (rc_cases hi).resolve_left ni
  obtain ⟨u,l⟩ := bo_exists w (bl_cols w data src hi ni) (rc_null am_refl) ha
  obtain ⟨v,h'⟩ := bo_exists w (bl_cols w data out hi ni) (rc_null am_refl) ha
  have uv := bb_before w data out hi ni rz (fun j x y hj _ ji div =>
    ih j hj ji x y (fun pj => pi' (cd_trans w pj div))) ai l h'
  have grp := an_group w
  obtain ⟨b,ur⟩ := grp.reversible.toProbeSum.total u r
  obtain ⟨c,vt⟩ := grp.reversible.toProbeSum.total v t
  have bc := rule i b c hi pi'
    (bo_next ha l ai (.inl ⟨cd_zero w hi am_refl,r,bl_end w unit src hi ni gr,ur⟩))
    (bo_next ha h' ai (.inl ⟨cd_zero w hi am_refl,t,bl_end w unit out hi ni ht,vt⟩))
  obtain ⟨s,zr,_⟩ := am_total w rz r
  exact am_move w zr am_refl am_refl (grp.cancel (ag_distrib w ur uv zr bc) vt am_refl)

#print axioms BBFactors
#print axioms bb_before
#print axioms bb_cancel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
