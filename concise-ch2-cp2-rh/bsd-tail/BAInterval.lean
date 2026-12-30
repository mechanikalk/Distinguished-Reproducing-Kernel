import BACompare
import BAExtract
import BASmall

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}

/-- One interval gives at least 1/m in the negative part after division
    by the index. The endpoint is chosen before clearing any divisions. -/
def BAInterval (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (m b n : X) : Prop :=
  rc_count Q e o n ∧ Smaller Q e o b n ∧
  ∀ l y, rc_count Q e o l → BOScan Q e o (BACharge Q e o F l) o n y →
    ∃ i r c, BOScan Q e o (BACharge Q e o F l) o b i ∧
      rc_count Q e o r ∧ IntrinsicSum Q i r y ∧ am_mul Q e o m r c ∧ Within Q e o l c

theorem ba_beyond (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (four : am_mul Q e o a a m)
    (hb : rc_count Q e o b) (hn : rc_count Q e o n) (nz : ¬ SameRow Q n o)
    (nn : am_mul Q e o n n s) (total : BOTotal Q e o (BAOnes Q e) n t)
    (mv : am_mul Q e o m v x) (xs : Within Q e o x s)
    (same : Within Q e o n b → SameRow Q v t) : Smaller Q e o b n := by
  have hm := count_mul w (rc_succ (count_one w) two) (rc_succ (count_one w) two) four
  have no : ¬ Within Q e o n b := by
    intro le
    have zero : IntrinsicSum Q v o v := (rc_add_zero w am_refl).mpr am_refl
    have tv : Within Q e o t v :=
      ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr (am_rev (same le))⟩
    have eo := ba_extract w two four (count_one w) (rc_null am_refl) hn nz nn total
      mv xs am_one_left am_one_left (am_zero_right w (cd_axis w (count_mul w hn hn nn)))
      zero tv (am_zero_right w (cd_axis w hm))
    exact read_no_back w (show Smaller Q e o o e from
      ⟨e,count_one w,am_one_live w,((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1⟩) eo
  obtain ⟨d,hd,bn|nb⟩ := rc_distance w hb hn
  · refine ⟨d,hd,?_,bn⟩
    intro dz
    exact no ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr
      (am_rev ((rc_add_zero w dz).mp bn))⟩
  exact (no ⟨d,hd,nb⟩).elim

theorem ba_interval (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e a) (four : am_mul Q e o a a m)
    (data : BOData Q e o G) (unit : G e e)
    (filter : ∀ d x y, BUCoeff Q e o A B h d x → G d y → SameRow Q y o ∨ SameRow Q y x)
    (blank : ∀ d x, rc_count Q e o d → ¬ SameRow Q d o → ¬ SameRow Q d e →
      Within Q e o d b → G d x → SameRow Q x o)
    (hb : rc_count Q e o b) (nb : ¬ SameRow Q b o) (small : BASmall Q e o G m) :
    ∃ n, BAInterval Q e o (BUCoeff Q e o A B h) m b n := by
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
  obtain ⟨i,r,old,hr,ir,p,q,z,lv,sr,pq,uz⟩ := ba_compare w data unit filter blank hb nb
    hl hn nn atN lt' ⟨d,hd,bd⟩ scan fold
  have ha := rc_succ (count_one w) two
  obtain ⟨c,_,mr⟩ := cd_mul w (count_mul w ha ha four) hr
  exact ⟨i,r,c,old,hr,ir,mr,ba_extract w two four hl hr hn nz nn tri mv xs lt' lv sr pq uz mr⟩

#print axioms BAInterval
#print axioms ba_beyond
#print axioms ba_interval
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
