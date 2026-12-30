import BYjSparse
import BWnNext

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

/-- The successor of the greatest fitting root plus four times the
    number of primes through n. No row, support or precision enters. -/
def BYlCut (Q : X → X → Prop) (e o n r : X) : Prop :=
  ∃ q u l p a b, BWnRoot Q e o n q ∧ IntrinsicSum Q q e u ∧
    BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l ∧
    rc_count Q e o l ∧ IntrinsicSum Q e e p ∧ am_mul Q e o p p a ∧
    am_mul Q e o a l b ∧ IntrinsicSum Q u b r

theorem byl_choose (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n) :
    ∃ r, BYlCut Q e o n r := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,root⟩ := bwn_root w hn
  obtain ⟨u,qu⟩ := plus q e
  obtain ⟨l,scan⟩ := bo_exists w (bfs_keep w (ba_ones w) (bpg_prime w)) (rc_null am_refl) hn
  have hl : rc_count Q e o l := by
    refine bsz_div_scan w ?_ scan
    rintro _ _ _ _ (⟨_,eq⟩|⟨_,eq⟩)
    · exact count_move w (count_one w) (am_rev eq)
    exact rc_null eq
  obtain ⟨p,two⟩ := plus e e
  have hp := rc_succ (count_one w) two
  obtain ⟨a,ha,pp⟩ := cd_mul w hp hp
  obtain ⟨b,_,al⟩ := cd_mul w ha hl
  obtain ⟨r,ub⟩ := plus u b
  exact ⟨r,q,u,l,p,a,b,root,qu,scan,hl,two,pp,al,ub⟩

theorem byl_cut (w : rw_marked Q e o f M D P) (hn : rc_count Q e o n)
    (cut : BYlCut Q e o n r) :
    rc_count Q e o r ∧ ¬ SameRow Q r o ∧
    ∃ z l p a, am_mul Q e o r r z ∧ Within Q e o n z ∧
      BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n l ∧
      IntrinsicSum Q e e p ∧ am_mul Q e o p p a ∧
      ∃ b, am_mul Q e o a l b ∧ Within Q e o b r := by
  obtain ⟨q,u,l,p,a,b,root,qu,scan,hl,two,pp,al,ub⟩ := cut
  have hp := rc_succ (count_one w) two
  have hb := count_mul w (count_mul w hp hp pp) hl al
  have hu := rc_succ root.1 qu
  have hr := count_add w hu hb ub
  have nr := (ro_rise w (roc_nonnegative w hb)
    ⟨roc_nonnegative w hu,roc_live w root.1 qu⟩ (an_swap w ub)).2
  obtain ⟨s,_,uu⟩ := cd_mul w hu hu
  obtain ⟨z,_,rr⟩ := cd_mul w hr hr
  have nz := within_trans w (bwn_next w hn root qu uu) (be_both w hu hr ⟨b,hb,ub⟩ uu rr)
  exact ⟨hr,nr,z,l,p,a,rr,nz,scan,two,pp,b,al,u,hu,an_swap w ub⟩

theorem byl_unique (w : rw_marked Q e o f M D P) (_hn : rc_count Q e o n)
    (left : BYlCut Q e o n r) (right : BYlCut Q e o n t) : SameRow Q r t := by
  obtain ⟨q,u,l,p,a,b,first,qu,scan,_,two,pp,al,ub⟩ := left
  obtain ⟨j,v,k,m,c,d,second,jv,other,_,two',mm,ck,vd⟩ := right
  have nn : Within Q e o n n := bo_inside w
  have qj := count_bound_antisymm w (bwn_root_mono w first second nn)
    (bwn_root_mono w second first nn)
  have grp := an_group w
  have uv := grp.single ((ag_rows w qj am_refl am_refl).mp qu) jv
  have src := bfs_keep w (ba_ones w) (bpg_prime w)
  have lk := bo_prefix w am_refl (fun i j a b hi ni _ => src.2.2 i j a b hi ni)
    scan other am_refl
  have pm := grp.single two two'
  have bd := am_congr w al ck (am_congr w pp mm pm pm) lk
  exact grp.single ((ag_rows w uv bd am_refl).mp ub) vd

#print axioms BYlCut
#print axioms byl_choose
#print axioms byl_cut
#print axioms byl_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
