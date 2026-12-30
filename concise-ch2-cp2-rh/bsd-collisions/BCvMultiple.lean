import BCvRows
import BCvThird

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

/-- With two distinct abscissas fixed, every other one has the same
    sum with them, namely zero at the prime. -/
theorem bcv_multiple_sum (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (zp : Smaller Q e o z p)
    (xt : BCvValue Q e o A B p x t) (yt : BCvValue Q e o A B p y t)
    (zt : BCvValue Q e o A B p z t)
    (ne : ¬ SameRow Q x y) (nx : ¬ SameRow Q x z) (ny : ¬ SameRow Q y z)
    (xy : IntrinsicSum Q x y l) (lz : IntrinsicSum Q l z r) : BVNull Q e o p r := by
  obtain ⟨_,old⟩ := bcu_quot w (cd_axis w hx) (cd_axis w hy) A
  obtain ⟨_,new⟩ := bcu_quot w (cd_axis w hx) (cd_axis w hz) A
  have nh := bcv_cubic_factor w hp hA hx hy xp yp xt yt ne old
  have nk := bcv_cubic_factor w hp hA hx hz xp zp xt zt nx new
  obtain ⟨g,yg⟩ := (an_group w).reversible.onto y z
  obtain ⟨_,gr,_⟩ := am_total w (az_diff_axis w (cd_axis w hy) (cd_axis w hz) yg) r
  have ns := bv_null_diff w hp nh nk (bcu_quot_step w old new xy lz yg gr)
  exact bcv_cancel_gap w hp hy hz yp zp ny yg
    (.inl (count_add w (count_add w hx hy xy) hz lz)) gr ns

/-- A fourth representative distinct from the first two must be the third. -/
theorem bcv_multiple_unique (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A)
    (hx : rc_count Q e o x) (hy : rc_count Q e o y) (hz : rc_count Q e o z)
    (hs : rc_count Q e o s)
    (xp : Smaller Q e o x p) (yp : Smaller Q e o y p) (zp : Smaller Q e o z p)
    (sp : Smaller Q e o s p)
    (xt : BCvValue Q e o A B p x t) (yt : BCvValue Q e o A B p y t)
    (zt : BCvValue Q e o A B p z t) (st : BCvValue Q e o A B p s t)
    (ne : ¬ SameRow Q x y) (nx : ¬ SameRow Q x z) (ny : ¬ SameRow Q y z)
    (ex : ¬ SameRow Q x s) (ey : ¬ SameRow Q y s) : SameRow Q z s := by
  have grp := an_group w
  obtain ⟨l,xy⟩ := grp.reversible.toProbeSum.total x y
  obtain ⟨_,lz⟩ := grp.reversible.toProbeSum.total l z
  obtain ⟨_,ls⟩ := grp.reversible.toProbeSum.total l s
  have nr := bcv_multiple_sum w hp hA hx hy hz xp yp zp xt yt zt ne nx ny xy lz
  have nq := bcv_multiple_sum w hp hA hx hy hs xp yp sp xt yt st ne ex ey xy ls
  obtain ⟨d,zd⟩ := grp.reversible.onto z s
  have nd := bv_null_diff w hp nr nq (bp_sum w lz ls zd)
  exact bv_unique w hp hz hs zp sp ⟨d,zd,nd⟩ (bv_equal w hp am_refl)

/-- Keep the last hit and the actual earlier scan, with its endpoint
    strictly below that hit. -/
theorem bcv_multiple_last (w : rw_marked Q e o f M D P)
    (scan : CountRead Q e o C m a i) :
    SameRow Q a o ∨ ∃ n j b k, CountRead Q e o C n b k ∧ IntrinsicSum Q b e a ∧
      IntrinsicSum Q n e j ∧ C j ∧ Within Q e o j m := by
  refine (scan (fun m a i => CountRead Q e o C m a i ∧ (SameRow Q a o ∨
    ∃ n j b k, CountRead Q e o C n b k ∧ IntrinsicSum Q b e a ∧
      IntrinsicSum Q n e j ∧ C j ∧ Within Q e o j m))
    (fun _ _ _ mo ao io => ⟨count_read_start mo ao io,.inl ao⟩) ?_).2
  rintro m n a i b k hm ⟨old,prev⟩ mn next
  refine ⟨count_read_next hm old mn next,?_⟩
  rcases next with ⟨hit,ab,ik⟩|⟨_,ab,_⟩
  · exact .inr ⟨m,n,a,i,old,ab,mn,hit,bo_inside w⟩
  rcases prev with ao|⟨r,j,d,g,read,da,rj,cj,jm⟩
  · exact .inl (am_trans (am_rev ab) ao)
  exact .inr ⟨r,j,d,g,read,(ag_rows w am_refl am_refl ab).mp da,rj,cj,
    within_trans w jm ⟨e,count_one w,mn⟩⟩

#print axioms bcv_multiple_sum
#print axioms bcv_multiple_unique
#print axioms bcv_multiple_last
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
