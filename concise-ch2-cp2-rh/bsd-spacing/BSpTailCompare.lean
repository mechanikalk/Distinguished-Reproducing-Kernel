import BSpTailIndex

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P F G : X → X → Prop}
variable {e o f a b l m n s t u v y : X}

/-- Only increments strictly beyond b enter the bound. The price scan
    is on the original coefficients and the spacing scan on the filtered ones. -/
theorem bsp_tail_compare (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (data : BOData Q e o G) (unit : G e e)
    (filter : ∀ d x y, rc_count Q e o d → ¬ SameRow Q d o →
      F d x → G d y → SameRow Q y o ∨ SameRow Q y x)
    (blank : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → ¬ SameRow Q d e →
      Within Q e o d b → G d x → SameRow Q x o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (hl : rc_count Q e o l)
    (hn : rc_count Q e o n) (nn : am_mul Q e o n n s)
    (atN : BKAt Q e o (BAOnes Q e) n e t) (lt' : am_mul Q e o l t u)
    (bn : Within Q e o b n) (scan : BOScan Q e o (BACharge Q e o F l) o n y)
    (fold : BOScan Q e o (BLAt Q e o (BAOnes Q e) G n) o n v) :
    ∃ i r, BOScan Q e o (BACharge Q e o F l) o b i ∧ rc_count Q e o r ∧ IntrinsicSum Q i r y ∧
      ∃ p q z, am_mul Q e o l v p ∧ am_mul Q e o s r q ∧
        IntrinsicSum Q p q z ∧ Within Q e o u z := by
  let R := BACharge Q e o F l
  let T' := BLAt Q e o (BAOnes Q e) G n
  have obs := bl_at_data w (ba_ones w) data hn
  have hs := count_mul w hn hn nn
  refine (scan (fun d a => BOScan Q e o R o d a ∧
    (∀ x, Within Q e o b d → BOScan Q e o T' o d x →
      ∃ i r, BOScan Q e o R o b i ∧ rc_count Q e o r ∧ IntrinsicSum Q i r a ∧
      ∃ p q z, am_mul Q e o l x p ∧ am_mul Q e o s r q ∧
        IntrinsicSum Q p q z ∧ Within Q e o u z)) ?_ ?_).2 v bn fold
  · intro d a dz az
    refine ⟨bo_start dz az,?_⟩
    rintro _ ⟨j,hj,bj⟩ _
    exact (nb (ro_proper w (roc_nonnegative w hb) (roc_nonnegative w hj)
      ((ag_rows w am_refl am_refl dz).mp bj)).1).elim
  intro j d a c hj ih jd step
  have now := bo_next hj ih.1 jd step
  have hd := rc_succ hj jd
  have nd := roc_live w hj jd
  refine ⟨now,?_⟩
  intro x bd part
  rcases hs_row_cases w b d with eq|ne
  · have db : Within Q e o d b := ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev eq)⟩
    have xt := ba_first w data unit hn atN blank nd db part
    exact ⟨c,o,bsp_tail_rename w src now (am_rev eq),rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl,
      u,o,u,am_move w lt' am_refl (am_rev xt) am_refl,am_zero_right w (cd_axis w hs),
      (rc_add_zero w am_refl).mpr am_refl,bo_inside w⟩
  obtain ⟨x₁,old⟩ := bo_exists w obs (rc_null am_refl) hj
  obtain ⟨i,r,read,hr,ir,bound⟩ := ih.2 x₁ (bqh_back w jd bd ne) old
  obtain ⟨z,term⟩ := obs.1 d hd nd
  have add := bk_next w obs hj jd old term part
  obtain ⟨_,k,hit,ak⟩ := step.resolve_right (fun no => no.1 (cd_zero w hd am_refl))
  obtain ⟨g,rk⟩ := (an_group w).reversible.toProbeSum.total r k
  let P' := fun d x => rc_count Q e o d ∧ ¬ SameRow Q d o ∧ F d x
  have valid : BACharge Q e o P' l d k := by
    obtain ⟨hk,z,dz,sign⟩ := hit
    exact ⟨hk,z,⟨hd,nd,dz⟩,sign⟩
  have agree : ∀ d x y, P' d x → G d y → SameRow Q y o ∨ SameRow Q y x :=
    fun d x y obs => filter d x y obs.1 obs.2.1 obs.2.2
  exact ⟨i,g,read,count_add w hr valid.1 rk,az_rotate w ir rk ak,
    ba_extend w hl hs add rk bound (fun _ _ _ => ba_column w agree hl hn nn hd nd valid term)⟩

theorem bsp_tail_interval (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (four : am_mul Q e o a a m)
    (src : BOData Q e o F) (data : BOData Q e o G) (unit : G e e)
    (filter : ∀ d x y, rc_count Q e o d → ¬ SameRow Q d o →
      F d x → G d y → SameRow Q y o ∨ SameRow Q y x)
    (blank : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → ¬ SameRow Q d e →
      Within Q e o d b → G d x → SameRow Q x o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (small : BASmall Q e o G m) :
    ∃ n, BAInterval Q e o F m b n := by
  obtain ⟨n,v,x,s,hn,nz,total,mv,nn,xs⟩ := small
  obtain ⟨t,atN⟩ := (bk_at_data w (ba_ones w) hn).1 e (count_one w) (am_one_live w)
  have fold := ba_fold w data hn total
  have tri := ba_unit_at w hn atN
  have bn := ba_beyond w two four hb hn nz nn tri mv xs
    (fun le => ba_first w data unit hn atN blank nz le fold)
  refine ⟨n,hn,bn,?_⟩
  intro l y hl scan
  obtain ⟨d,hd,_,bd⟩ := bn
  obtain ⟨u,lt',_⟩ := am_total w (cd_axis w hl) t
  obtain ⟨i,r,old,hr,ir,p,q,z,lv,sr,pq,uz⟩ := bsp_tail_compare w src data unit filter blank hb nb
    hl hn nn atN lt' ⟨d,hd,bd⟩ scan fold
  have ha := rc_succ (count_one w) two
  obtain ⟨c,_,mr⟩ := cd_mul w (count_mul w ha ha four) hr
  exact ⟨i,r,c,old,hr,ir,mr,ba_extract w two four hl hr hn nz nn tri mv xs lt' lv sr pq uz mr⟩

#print axioms bsp_tail_compare
#print axioms bsp_tail_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
