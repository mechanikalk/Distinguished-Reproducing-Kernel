import OPQuarterLift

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

/-- A finite interval has a greatest reading. At a new endpoint
    compare its value with the one retained on the preceding interval. -/
theorem op_peak_prefix (w : rw_marked Q e o f M D P) (F : X → X → Prop)
    (all : ∀ i, rc_count Q e o i → ∃ v, F i v)
    (values : ∀ i v, rc_count Q e o i → F i v → rc_count Q e o v)
    (single : ∀ i j v u, rc_count Q e o i → rc_count Q e o j →
      SameRow Q i j → F i v → F j u → SameRow Q v u)
    (ha : rc_count Q e o a) :
    ∃ i v, rc_count Q e o i ∧ Within Q e o i a ∧ F i v ∧
      ∀ j u, rc_count Q e o j → Within Q e o j a → F j u → Within Q e o u v := by
  refine rc_induct ha (fun m => ∃ i v, rc_count Q e o i ∧ Within Q e o i m ∧ F i v ∧
    ∀ j u, rc_count Q e o j → Within Q e o j m → F j u → Within Q e o u v) ?_ ?_
  · intro m mo
    have hm : rc_count Q e o m := rc_null mo
    obtain ⟨v,mv⟩ := all m hm
    refine ⟨m,v,hm,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,mv,?_⟩
    rintro j u hj ⟨d,hd,jd⟩ ju
    have jo := (ro_proper w (roc_nonnegative w hj) (roc_nonnegative w hd)
      ((ag_rows w am_refl am_refl mo).mp jd)).1
    have uv := single j m u v hj hm (am_trans jo (am_rev mo)) ju mv
    exact ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr uv⟩
  rintro m n hm ⟨i,v,hi,im,iv,old⟩ mn
  have hn := rc_succ hm mn
  obtain ⟨y,ny⟩ := all n hn
  have both : ∀ j u, rc_count Q e o j → Within Q e o j n → F j u →
      Within Q e o u v ∨ Within Q e o u y := by
    intro j u hj jn ju
    rcases odd_upper w mn jn with jm|eq
    · exact .inl (old j u hj jm ju)
    exact .inr ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (single j n u y hj hn eq ju ny)⟩
  rcases op_bound w (values i v hi iv) (values n y hn ny) with vy|⟨d,hd,_,yd⟩
  · refine ⟨n,y,hn,⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩,ny,?_⟩
    exact fun j u hj jn ju => (both j u hj jn ju).elim (fun uv => within_trans w uv vy) id
  refine ⟨i,v,hi,within_trans w im ⟨e,count_one w,mn⟩,iv,?_⟩
  exact fun j u hj jn ju => (both j u hj jn ju).elim id (fun uy => within_trans w uy ⟨d,hd,yd⟩)

/-- Subtract a period whenever the index exceeds the first interval.
    Each return preserves the reading up to its row. -/
theorem op_peak_period (w : rw_marked Q e o f M D P) (F : X → X → Prop)
    (all : ∀ i, rc_count Q e o i → ∃ v, F i v)
    (single : ∀ i j v u, rc_count Q e o i → rc_count Q e o j →
      SameRow Q i j → F i v → F j u → SameRow Q v u)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (period : ∀ i j v, rc_count Q e o i → IntrinsicSum Q i a j → F i v → F j v)
    (first : ∀ j u, rc_count Q e o j → Within Q e o j a → F j u → Within Q e o u v) :
    ∀ j u, rc_count Q e o j → F j u → Within Q e o u v := by
  intro j u hj
  refine row_count_descent w (fun t => ∀ y, F t y → Within Q e o y v) ?_ hj u
  intro t ht ih y ty
  rcases op_bound w ht ha with ta|⟨d,hd,_,ad⟩
  · exact first t y ht ta ty
  have da := an_swap w ad
  obtain ⟨z,dz⟩ := all d hd
  have yz := single t t y z ht ht am_refl ty (period d t z hd da dz)
  exact within_trans w ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr yz⟩
    (ih d hd ⟨a,ha,na,da⟩ z dz)

/-- At a maximum the second translate cannot exceed that maximum.
    The sum rule therefore makes the successor attain it as well.
    Propagate to the period and one step further. -/
theorem op_peak_constant (w : rw_marked Q e o f M D P) (F : X → X → Prop)
    (_hb : rc_count Q e o b)
    (all : ∀ i, rc_count Q e o i → ∃ v, F i v)
    (bound : ∀ i v, rc_count Q e o i → F i v → rc_count Q e o v ∧ Within Q e o v b)
    (single : ∀ i j v u, rc_count Q e o i → rc_count Q e o j →
      SameRow Q i j → F i v → F j u → SameRow Q v u)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o)
    (period : ∀ i j v, rc_count Q e o i → IntrinsicSum Q i a j → F i v → F j v)
    (hg : rc_count Q e o g)
    (avg : ∀ i j k x y z, rc_count Q e o i → IntrinsicSum Q i e j →
      IntrinsicSum Q i g k → F i x → F j y → F k z →
      ∃ h, IntrinsicSum Q x x h ∧ IntrinsicSum Q y z h)
    (fo : F o x) (fe : F e y) : SameRow Q x y := by
  obtain ⟨i,v,hi,⟨c,hc,ic⟩,iv,first⟩ := op_peak_prefix w F all
    (fun t z ht tz => (bound t z ht tz).1) single ha
  have cap := op_peak_period w F all single ha na period first
  have plus := (an_group w).reversible.toProbeSum.total
  have reach : ∀ d, rc_count Q e o d → ∀ j u, IntrinsicSum Q i d j →
      F j u → SameRow Q u v := by
    intro d hd
    refine rc_induct hd (fun t => ∀ j u, IntrinsicSum Q i t j → F j u → SameRow Q u v) ?_ ?_
    · intro t to' j u ij ju
      exact single j i u v (count_add w hi (rc_null to') ij) hi
        (am_rev ((rc_add_zero w to').mp ij)) ju iv
    intro t l ht ih tl j u il ju
    obtain ⟨n,it⟩ := plus i t
    have hn := count_add w hi ht it
    have nj := (rc_add_step w tl it).mp il
    obtain ⟨p,np⟩ := all n hn
    have pv := ih n p it np
    obtain ⟨k,ng⟩ := plus n g
    have hk := count_add w hn hg ng
    obtain ⟨z,kz⟩ := all k hk
    obtain ⟨h,pp,uz⟩ := avg n j k p u z hn nj ng np ju kz
    have vv := (ag_rows w pv pv am_refl).mp pp
    obtain ⟨s,uv⟩ := plus u v
    have hs := (op_shift w uz uv).mpr (cap k z hk kz)
    exact count_bound_antisymm w (cap j u (rc_succ hn nj) ju)
      ((op_shift w vv (an_swap w uv)).mp hs)
  have ax := period o a x (rc_null am_refl)
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) a).1 fo
  obtain ⟨j,ae⟩ := plus a e
  have jy := period e j y (count_one w) (an_swap w ae) fe
  obtain ⟨d,ce⟩ := plus c e
  have id' := (rc_add_step w ce ic).mpr ae
  exact am_trans (reach c hc a x ic ax) (am_rev (reach d (rc_succ hc ce) j y id' jy))

#print axioms op_peak_prefix
#print axioms op_peak_period
#print axioms op_peak_constant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
