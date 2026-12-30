import BCvGainSize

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

/-- The coefficient saving at a retained prime propagates to all
    positive multiples, with no further restriction on the cofactor. -/
theorem bcv_gain (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (pn : CountDvd Q e o p n)
    (two : IntrinsicSum Q e e i) (hu : rc_count Q e o u) (uv : IntrinsicSum Q u e v)
    (vv : IntrinsicSum Q v v t) (uq : am_mul Q e o u i q) (qv : IntrinsicSum Q q v g)
    (twice : IntrinsicSum Q g g j) (big : Within Q e o j p)
    (saving : ∀ a z r l, BUCoeff Q e o A B h p a → am_mul Q e o v a z →
      IntrinsicSum Q p i r → am_mul Q e o u r l → Box Q e o z l)
    (fx : BUCoeff Q e o A B h n x) :
    ∀ y d k, am_mul Q e o t x y → IntrinsicSum Q u v d → am_mul Q e o d n k →
      Box Q e o y k := by
  intro y d k tx sum dn
  obtain ⟨m,hm,pm⟩ := pn
  have plus := (an_group w).reversible.toProbeSum.total
  have hi := rc_succ (count_one w) two
  have hv := rc_succ hu uv
  obtain ⟨r,pu⟩ := plus p i
  obtain ⟨l,hl,ur⟩ := cd_mul w hu (count_add w hp.1 hi pu)
  obtain ⟨s,lv⟩ := plus l v
  obtain ⟨b,_,sm⟩ := cd_mul w (count_add w hl hv lv) hm
  obtain ⟨_,vx,_⟩ := am_total w (cd_axis w hv) x
  have base := bcv_gain_step w hA hB hh hp keep hm pm nn hv
    (fun a z fa va => saving a z r l fa va pu ur) fx vx lv sm
  obtain ⟨_,bb⟩ := plus b b
  have bound := bcv_gain_size w hp.1 hm hn pm hi hu uv uq qv twice big
    pu ur lv sm bb sum dn
  exact be_extent w bound (bq_box_mul w (be_self w hi) base
    (bhc_assoc w ((ri_double w two).mpr vv) vx tx) ((ri_double w two).mpr bb))

#print axioms bcv_gain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
