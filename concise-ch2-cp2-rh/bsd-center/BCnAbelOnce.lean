import BCnBase

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f n t b y : X}

def BCnAbelMul (Q : X → X → Prop) (e o : X) (G F : X → X → Prop) (d x : X) : Prop :=
  ∃ u v, G d u ∧ F d v ∧ am_mul Q e o u v x

def BCnAbelDiff (Q : X → X → Prop) (e : X) (F : X → X → Prop) (d z : X) : Prop :=
  ∃ b x y, IntrinsicSum Q d e b ∧ F d x ∧ F b y ∧ IntrinsicSum Q y z x

/-- At each prefix the weighted sum equals the new sum plus the
    prefix of the readings times the weight at the following index. -/
theorem bcn_abel_once (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (nb : IntrinsicSum Q n e b) (last : F b y) (yo : SameRow Q y o)
    (scan : BOScan Q e o (BCnAbelMul Q e o G F) o n t) :
    BOScan Q e o (BCnAbelMul Q e o (BOScan Q e o G o) (BCnAbelDiff Q e F)) o n t := by
  let H := BCnAbelMul Q e o (BOScan Q e o G o) (BCnAbelDiff Q e F)
  have grp := an_group w
  have partials : ∀ c z, IntrinsicSum Q n e c → F c z →
      ∃ p u v, BOScan Q e o G o n p ∧ BOScan Q e o H o n u ∧
        am_mul Q e o p z v ∧ IntrinsicSum Q u v t := by
    refine scan (fun i s => ∀ c z, IntrinsicSum Q i e c → F c z →
      ∃ p u v, BOScan Q e o G o i p ∧ BOScan Q e o H o i u ∧
        am_mul Q e o p z v ∧ IntrinsicSum Q u v s) ?_ ?_
    · intro i s io so _ _ _ _
      exact ⟨o,s,o,bo_start io am_refl,bo_start io so,am_zero_left,
        (rc_add_zero w am_refl).mpr am_refl⟩
    intro i d s r hi ih id' step c z dc cz
    have hd := rc_succ hi id'
    obtain ⟨hit,m,⟨a,x,da,dx,ax⟩,sm⟩ :=
      step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
    obtain ⟨p,u,v,old,prev,px,uv⟩ := ih d x id' dx
    obtain ⟨q,pa⟩ := grp.reversible.toProbeSum.total p a
    have cur := bo_next hi old id' (.inl ⟨hit,a,da,pa⟩)
    have rq := am_star_axis w (whole_real w (bo_signed w data cur))
    obtain ⟨l,zl⟩ := grp.reversible.onto z x
    obtain ⟨k,ql,_⟩ := am_total w rq l
    obtain ⟨h,qz,_⟩ := am_total w rq z
    obtain ⟨j,qx,_⟩ := am_total w rq x
    obtain ⟨g,uk⟩ := grp.reversible.toProbeSum.total u k
    have uj := az_rotate w uv (ad_right w grp pa px ax qx) sm
    have gh := defect_assoc w uk (ag_distrib w (an_swap w zl) ql qz qx) uj
    exact ⟨q,g,h,cur,bo_next hi prev id'
      (.inl ⟨hit,k,⟨q,l,cur,⟨c,x,z,dc,dx,cz,zl⟩,ql⟩,uk⟩),qz,gh⟩
  obtain ⟨_,_,_,_,out,py,uv⟩ := partials b y nb last
  exact ba_fold_move w out ((rc_add_zero w ((am_zero w py).mpr (.inr yo))).mp uv)

#print axioms BCnAbelMul
#print axioms BCnAbelDiff
#print axioms bcn_abel_once
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
