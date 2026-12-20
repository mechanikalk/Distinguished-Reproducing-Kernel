import AbcRaisedPair

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d k l z a b W U : X}

/-- Keep pairs of d-th powers and require the label's l-th power
    to fit under the same output factor z. -/
def AbcRaisedSlice (Q : X → X → Prop) (e o d k l z a b j : X) : Prop :=
  AbcRaisedPair Q e o d a b ∧ AbcOutputSlice Q e o k l z a b j ∧
    ∃ x, rpow_at Q e o j l x ∧ Within Q e o x z

def AbcRaisedRoot (Q : X → X → Prop) (e o d : X) : Prop :=
  ∀ k l, rc_count Q e o k → (¬ SameRow Q k o) → IntrinsicSum Q k e l →
    ∃ Z, rc_count Q e o Z ∧ (¬ SameRow Q Z o) ∧
      ∀ z, rc_count Q e o z → Smaller Q e o Z z →
        ∃ W U x, rc_count Q e o W ∧ IntrinsicSum Q W e U ∧ rpow_at Q e o U l x ∧
          Within Q e o x z ∧ AbcAtMost Q e o W (AbcRaisedSlice Q e o d k l z)

theorem abc_raised_root_forward (w : rw_marked Q e o f M D P)
    (d : X) (all : AbcUniform Q e o) : AbcRaisedRoot Q e o d := by
  intro k l hk nk kl
  obtain ⟨Z,hZ,nZ,cap⟩ := (abc_output_root w).mp all k l hk nk kl
  refine ⟨Z,hZ,nZ,?_⟩
  intro z hz Zz
  obtain ⟨W,U,x,hW,wu,ul,xz,bound⟩ := cap z hz Zz
  refine ⟨W,U,x,hW,wu,ul,xz,?_⟩
  exact abc_fewer bound fun _ _ _ hit => hit.2.1

/-- The successor labels give distinct entries even at a single fixed pair. -/
theorem abc_raised_fill (w : rw_marked Q e o f M D P)
    (hW : rc_count Q e o W) (wu : IntrinsicSum Q W e U)
    (cap : AbcAtMost Q e o W (AbcRaisedSlice Q e o d k l z))
    (fill : ∀ j, rc_count Q e o j → (¬ SameRow Q j o) → Within Q e o j U →
      AbcRaisedSlice Q e o d k l z a b j) : False := by
  refine read_no_back w (show Smaller Q e o W U from ⟨e,count_one w,am_one_live w,wu⟩)
    (cap U (fun i _ _ j => IntrinsicSum Q i e j) (rc_succ hW wu) ?_ ?_)
  · rintro i hi ⟨g,hg,ng,ig⟩
    obtain ⟨r,hr,re⟩ := (rc_cases hg).resolve_left ng
    obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
    have jU : Within Q e o j U :=
      ⟨r,hr,an_swap w (az_rotate w re (an_swap w ij) (an_swap w ig))⟩
    exact ⟨a,b,j,ij,fill j (rc_succ hi ij) (roc_live w hi ij) jU⟩
  exact fun _ _ _ _ _ _ _ _ ij ts _ _ js => rc_injective w ij ts js

/-- At index 2k+1 each label through W+1 meets both slice tests.
    The listing bound therefore limits z, and c < z^(k+1) limits the height. -/
theorem abc_raised_root_bound (w : rw_marked Q e o f M D P)
    (root : AbcRaisedRoot Q e o d) (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o) :
    ∃ Y, rc_count Q e o Y ∧ (¬ SameRow Q Y o) ∧
      ∀ a b c n r l x y, AbcPoint Q e o a b c n r → AbcRaisedPair Q e o d a b →
        IntrinsicSum Q k e l → rpow_at Q e o c k x → rpow_at Q e o r l y →
        Smaller Q e o y x → Within Q e o c Y := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨i,kk⟩ := plus k k
  obtain ⟨m,im⟩ := plus i e
  obtain ⟨M',mM⟩ := plus m e
  have hi := count_add w hk hk kk
  have hm := rc_succ hi im
  have hM := rc_succ hm mM
  have nm := abc_add_live w hi (count_one w) (abc_add_live w hk hk nk kk) im
  obtain ⟨Z,hZ,nZ,cap⟩ := root m M' hm nm mM
  obtain ⟨L,kL⟩ := plus k e
  obtain ⟨Y,ZL,hY,nY,_⟩ := abc_power w hZ nZ (rc_succ hk kL)
  refine ⟨Y,hY,nY,?_⟩
  intro a b c n r l x y point pair kl ck rl ex
  obtain ⟨_,_,z,_,_,cz⟩ := abc_repeat_legs w point
  have zZ : Within Q e o z Z := by
    refine (abc_order w cz.1 hZ).resolve_right ?_
    intro Zz
    obtain ⟨W,U,t,hW,wu,UM,tz,bound⟩ := cap z cz.1 Zz
    obtain ⟨hc,nc,_,_,hr,nr,_⟩ := abc_positive w point
    obtain ⟨g,cm,_⟩ := abc_power w hc nc hm
    refine abc_raised_fill w (a := a) (b := b) hW wu bound ?_
    intro j hj nj jU
    obtain ⟨s,jM,_⟩ := abc_power w hj nj hM
    have sz := within_trans w (abc_power_mono w hj (rc_succ hW wu) jU jM UM) tz
    obtain ⟨p,hp,jr⟩ := cd_mul w hj hr
    obtain ⟨q,pM,_⟩ := abc_power w hp (aq_live w jr nj nr) hM
    have qg := abc_output_lift w point cz kl kk im mM rl ck ex hj jM sz jr pM cm
    exact ⟨pair,⟨hj,nj,c,n,r,p,q,g,point,cz,jr,pM,cm,qg⟩,s,jM,sz⟩
  obtain ⟨h,_,zl,_⟩ := rpow_total w (cd_axis w cz.1) (rpow_count rl)
  have Zl := rpow_move w ZL am_refl ((an_group w).single kL kl) am_refl
  obtain ⟨g,hg,_,cg⟩ := (abc_output_height w point cz (count_one w) (am_one_live w)
    am_one_left kl rl ck zl).2 ex
  exact within_trans w ⟨g,hg,cg⟩ (abc_power_mono w cz.1 hZ zZ zl Zl)

#print axioms AbcRaisedSlice
#print axioms AbcRaisedRoot
#print axioms abc_raised_root_forward
#print axioms abc_raised_fill
#print axioms abc_raised_root_bound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
