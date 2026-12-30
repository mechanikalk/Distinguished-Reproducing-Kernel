import OPRootTotal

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

/-- A row below a successor either lies below the predecessor or
    agrees with it. -/
theorem op_box_last (w : rw_marked Q e o f M D P) (ib : IntrinsicSum Q i e b)
    (xb : Smaller Q e o x b) : Smaller Q e o x i ∨ SameRow Q x i := by
  obtain ⟨v,hv,nv,xv⟩ := xb
  obtain ⟨g,hg,gv⟩ := (rc_cases hv).resolve_left nv
  obtain ⟨t,xg⟩ := (an_group w).reversible.toProbeSum.total x g
  have ti := rc_injective w ((rc_add_step w gv xg).mp xv) ib am_refl
  have xi := (ag_rows w am_refl am_refl ti).mp xg
  rcases hs_row_cases w g o with go|ng
  · exact .inr ((rc_add_zero w go).mp xi)
  exact .inl ⟨g,hg,ng,xi⟩

/-- Permit an immediate proof of C at each input. After choosing the
    last input's image y, an earlier hit on y already proves C. Otherwise
    send the last target to the vacated row y and retain all others. -/
theorem op_box_force (w : rw_marked Q e o f M D P) (C : Prop)
    (hz : rc_count Q e o z) (hb : rc_count Q e o b) (bz : Smaller Q e o b z)
    (F : X → X → Prop)
    (all : ∀ t, rc_count Q e o t → Smaller Q e o t z →
      C ∨ ∃ c, rc_count Q e o c ∧ Smaller Q e o c b ∧ F t c)
    (hit : ∀ t u c d, rc_count Q e o t → Smaller Q e o t z →
      rc_count Q e o u → Smaller Q e o u z → (¬ SameRow Q t u) →
      F t c → F u d → SameRow Q c d → C) : C := by
  refine rc_induct hb (fun b => ∀ z, rc_count Q e o z → Smaller Q e o b z →
    ∀ F : X → X → Prop,
    (∀ t, rc_count Q e o t → Smaller Q e o t z →
      C ∨ ∃ c, rc_count Q e o c ∧ Smaller Q e o c b ∧ F t c) →
    (∀ t u c d, rc_count Q e o t → Smaller Q e o t z →
      rc_count Q e o u → Smaller Q e o u z → (¬ SameRow Q t u) →
      F t c → F u d → SameRow Q c d → C) → C) ?_ ?_ z hz bz F all hit
  · intro b bo z _ bz F all _
    rcases all b (rc_null bo) bz with done'|⟨c,hc,⟨v,hv,nv,cv⟩,_⟩
    · exact done'
    exact (nv (ro_proper w (roc_nonnegative w hc) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl bo).mp cv)).2).elim
  intro i b hi ih ib z _ bz F all hit
  obtain ⟨g,hg,ng,bg⟩ := bz
  obtain ⟨j,ig⟩ := (an_group w).reversible.toProbeSum.total i g
  have hj := count_add w hi hg ig
  have jz := (rc_add_step w ib (an_swap w ig)).mp (an_swap w bg)
  have last : Smaller Q e o j z := ⟨e,count_one w,am_one_live w,jz⟩
  rcases all j hj last with done'|⟨y,hy,yb,fy⟩
  · exact done'
  have lift : ∀ t, Smaller Q e o t j → Smaller Q e o t z := by
    rintro t ⟨v,hv,_,tv⟩
    exact pairing_below w jz ⟨v,hv,tv⟩
  let G : X → X → Prop := fun t c =>
    (F t c ∧ ¬ SameRow Q c y) ∨ (SameRow Q c y ∧ ∃ d, F t d ∧ SameRow Q d i)
  refine ih j hj ⟨g,hg,ng,ig⟩ G ?_ ?_
  · intro t ht tj
    have tz := lift t tj
    rcases all t ht tz with done'|⟨c,hc,cb,fc⟩
    · exact .inl done'
    rcases hs_row_cases w c y with cy|diff
    · have ne : ¬ SameRow Q t j := fun eq =>
        read_no_back w tj ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
      exact .inl (hit t j c y ht tz hj last ne fc fy cy)
    rcases op_box_last w ib cb with ci|ci
    · exact .inr ⟨c,hc,ci,.inl ⟨fc,diff⟩⟩
    have yi := (op_box_last w ib yb).resolve_right (fun eq => diff (am_trans ci (am_rev eq)))
    exact .inr ⟨y,hy,yi,.inr ⟨am_refl,c,fc,ci⟩⟩
  intro t u c d ht tj hu uj ne gc gd cd'
  rcases gc with ⟨fc,cy⟩|⟨cy,a,fa,ai⟩
  · rcases gd with ⟨fd,dy⟩|⟨dy,_⟩
    · exact hit t u c d ht (lift t tj) hu (lift u uj) ne fc fd cd'
    exact (cy (am_trans cd' dy)).elim
  rcases gd with ⟨_,dy⟩|⟨_,v,fv,vi⟩
  · exact (dy (am_trans (am_rev cd') cy)).elim
  exact hit t u a v ht (lift t tj) hu (lift u uj) ne fa fv (am_trans ai (am_rev vi))

/-- Some distinct input rows have related outputs on the same row.
    Existence on each input suffices, with arbitrary representatives
    and no uniqueness condition on the relation. -/
theorem op_box_collision (w : rw_marked Q e o f M D P)
    (hz : rc_count Q e o z) (hb : rc_count Q e o b) (bz : Smaller Q e o b z)
    (F : X → X → Prop)
    (all : ∀ t, rc_count Q e o t → Smaller Q e o t z →
      ∃ c, rc_count Q e o c ∧ Smaller Q e o c b ∧ F t c) :
    ∃ t u c d, rc_count Q e o t ∧ Smaller Q e o t z ∧ rc_count Q e o u ∧
      Smaller Q e o u z ∧ (¬ SameRow Q t u) ∧ F t c ∧ F u d ∧ SameRow Q c d := by
  refine op_box_force w _ hz hb bz F (fun t ht tz => .inr (all t ht tz)) ?_
  intro t u c d ht tz hu uz ne fc fd cd'
  exact ⟨t,u,c,d,ht,tz,hu,uz,ne,fc,fd,cd'⟩

#print axioms op_box_last
#print axioms op_box_force
#print axioms op_box_collision
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
