import AbcCeilingMass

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

variable {W U : X}

/-- A listing of positive labels in one comparison. There are no
    choices of summands or representatives built into the definition. -/
def AbcCapacity (Q : X → X → Prop) (e o W x y : X) : Prop :=
  ∀ (n : X) (T : X → X → Prop), rc_count Q e o n →
    (∀ i, rc_count Q e o i → Smaller Q e o i n →
      ∃ j z, T i j ∧ rc_count Q e o j ∧ (¬ SameRow Q j o) ∧
        am_mul Q e o j y z ∧ Smaller Q e o z x) →
    (∀ i l a b, T i a → T l b → SameRow Q a b → SameRow Q i l) →
    Within Q e o n W

/-- The first excluded label is W+1. Equality at its multiple is
    permitted because every observed comparison is strict. -/
theorem abc_capacity_iff (w : rw_marked Q e o f M D P)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (ny : ¬ SameRow Q y o)
    (hW : rc_count Q e o W) (wu : IntrinsicSum Q W e U) (uy : am_mul Q e o U y z) :
    AbcCapacity Q e o W x y ↔ Within Q e o x z := by
  have hU := rc_succ hW wu
  have hz := count_mul w hU hy uy
  have plus := (an_group w).reversible.toProbeSum.total
  constructor
  · intro cap
    refine (abc_order w hx hz).resolve_right ?_
    intro zx
    refine read_no_back w (show Smaller Q e o W U from ⟨e,count_one w,am_one_live w,wu⟩)
      (cap U (fun i j => IntrinsicSum Q i e j) hU ?_ ?_)
    · rintro i hi ⟨g,hg,ng,ig⟩
      obtain ⟨d,hd,de⟩ := (rc_cases hg).resolve_left ng
      obtain ⟨j,ij⟩ := plus i e
      have hj := rc_succ hi ij
      have jU : Within Q e o j U :=
        ⟨d,hd,an_swap w (az_rotate w de (an_swap w ij) (an_swap w ig))⟩
      obtain ⟨a,ha,jy⟩ := cd_mul w hj hy
      have az := abc_mul_mono w hj hy jU (abc_within_self w y) jy uy
      exact ⟨j,a,ij,hj,roc_live w hi ij,jy,(abc_order w hx ha).resolve_left
        fun xa => read_no_back w zx (within_trans w xa az)⟩
    exact fun _ _ _ _ ij lb jb => rc_injective w ij lb jb
  intro xz n T hn all sep
  refine abc_pigeon w (R := fun i p => ∃ j, T i j ∧ IntrinsicSum Q p e j) hn hW ?_ ?_
  · intro i hi il
    obtain ⟨j,a,tj,hj,nj,jy,ax⟩ := all i hi il
    obtain ⟨p,hp,pe⟩ := (rc_cases hj).resolve_left nj
    have az := (abc_order w hz (count_mul w hj hy jy)).resolve_left
      (fun za => read_no_back w ax (within_trans w xz za))
    have ju := (abc_dilate w hj hU hy ny (aq_comm w jy (cd_axis w hy))
      (aq_comm w uy (cd_axis w hy))).mpr az
    obtain ⟨d,hd,nd,jd⟩ := ju
    obtain ⟨s,ps⟩ := plus p d
    have se := (rc_add_step w pe (an_swap w ps)).mp (an_swap w jd)
    exact ⟨p,hp,⟨d,hd,nd,(ag_rows w am_refl am_refl (rc_injective w se wu am_refl)).mp ps⟩,
      j,tj,pe⟩
  rintro i l a b ⟨j,tj,aj⟩ ⟨s,ts,bs⟩ ab
  exact sep i l j s tj ts ((an_group w).single ((ag_rows w ab am_refl am_refl).mp aj) bs)

/-- A total count bound also bounds the labels of any fixed pair. -/
theorem abc_capacity_of_total {S : X → X → X → Prop}
    (cap : AbcAtMost Q e o W S)
    (includePair : ∀ j z, rc_count Q e o j → (¬ SameRow Q j o) →
      am_mul Q e o j y z → Smaller Q e o z x → S a b j) : AbcCapacity Q e o W x y := by
  intro n T hn all sep
  refine cap n (fun i _ _ j => T i j) hn ?_ ?_
  · intro i hi il
    obtain ⟨j,z,tj,hj,nj,jy,zx⟩ := all i hi il
    exact ⟨a,b,j,tj,includePair j z hj nj jy zx⟩
  exact fun i l _ _ j _ _ s tj ts _ _ js => sep i l j s tj ts js

#print axioms AbcCapacity
#print axioms abc_capacity_iff
#print axioms abc_capacity_of_total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
