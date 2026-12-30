import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f k u : X}

/-- The indices satisfy N + 2 = 3k, m = Nu + 5, v = ku and u + d = m. -/
def AbcBucketIndices (Q : X → X → Prop) (e o k u m v d : X) : Prop :=
  ∃ A T J F N I, IntrinsicSum Q e e A ∧ IntrinsicSum Q A e T ∧ IntrinsicSum Q T A J ∧
    am_mul Q e o T k F ∧ IntrinsicSum Q N A F ∧ am_mul Q e o N u I ∧
    IntrinsicSum Q I J m ∧ am_mul Q e o k u v ∧ IntrinsicSum Q u d m ∧
    rc_count Q e o N ∧ Within Q e o e N

/-- For k = x + 1 take N = 2x + k. Both u and ku are at most Nu,
    so adding five gives a positive gap above each. -/
theorem abc_bucket_indices (w : rw_marked Q e o f M D P)
    (hk : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o) :
    ∃ m v d, AbcBucketIndices Q e o k u m v d ∧
      rc_count Q e o m ∧ (¬ SameRow Q m o) ∧ rc_count Q e o v ∧ (¬ SameRow Q v o) ∧
      rc_count Q e o d ∧ (¬ SameRow Q d o) ∧ Smaller Q e o v m := by
  have law := an_group w
  have plus := law.reversible.toProbeSum.total
  obtain ⟨A,two⟩ := plus e e
  obtain ⟨T,three⟩ := plus A e
  obtain ⟨J,five⟩ := plus T A
  have hA := rc_succ (count_one w) two
  have hT := rc_succ hA three
  have hJ := count_add w hT hA five
  have nJ : ¬ SameRow Q J o := fun Jo => roc_live w hA three
    (ro_proper w (roc_nonnegative w hT) (roc_nonnegative w hA)
      ((ag_rows w am_refl am_refl Jo).mp five)).1
  obtain ⟨x,hx,xe⟩ := (rc_cases hk).resolve_left nk
  obtain ⟨y,hy,Ax⟩ := cd_mul w hA hx
  obtain ⟨b,_,Ak⟩ := cd_mul w hA hk
  obtain ⟨F,_,Tk⟩ := cd_mul w hT hk
  obtain ⟨N,yk⟩ := plus y k
  have yA := ag_distrib w xe Ax (am_one_right w (cd_axis w hA)) Ak
  have bk := ad_right w law three Ak am_one_left Tk
  have NA := an_swap w (az_rotate w (an_swap w yA) yk bk)
  have hN := count_add w hy hk yk
  have kN : Within Q e o k N := ⟨y,hy,an_swap w yk⟩
  have eN := within_trans w (show Within Q e o e k from ⟨x,hx,an_swap w xe⟩) kN
  obtain ⟨I,hI,Nu⟩ := cd_mul w hN hu
  obtain ⟨v,hv,ku⟩ := cd_mul w hk hu
  obtain ⟨m,IJ⟩ := plus I J
  have hm := count_add w hI hJ IJ
  have nm : ¬ SameRow Q m o := fun mo => nJ (ro_proper w (roc_nonnegative w hI)
    (roc_nonnegative w hJ) ((ag_rows w am_refl am_refl mo).mp IJ)).2
  have im : Smaller Q e o I m := ⟨J,hJ,nJ,IJ⟩
  have below {a : X} (ha : rc_count Q e o a) (aI : Within Q e o a I) :
      Smaller Q e o a m :=
    (abc_order w hm ha).resolve_left (fun ma => read_no_back w im (within_trans w ma aI))
  have self := abc_within_self w u
  obtain ⟨d,hd,nd,ud⟩ := below hu (abc_mul_mono w (count_one w) hu eN self am_one_left Nu)
  have vm := below hv (abc_mul_mono w hk hu kN self ku Nu)
  exact ⟨m,v,d,⟨A,T,J,F,N,I,two,three,five,Tk,NA,Nu,IJ,ku,ud,hN,eN⟩,
    hm,nm,hv,aq_live w ku nk nu,hd,nd,vm⟩

#print axioms AbcBucketIndices
#print axioms abc_bucket_indices
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
