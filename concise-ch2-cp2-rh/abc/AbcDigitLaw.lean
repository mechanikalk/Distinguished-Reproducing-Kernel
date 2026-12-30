import AbcIndices
import AbcDigits

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j u v x y : X}

/-- The degree may be represented by any name of its row. -/
theorem abc_digits_move (w : rw_marked Q e o f M D P)
    (digits : AbcDigits Q e o b g h) (hy : SameRow Q h y) : AbcDigits Q e o b g y := by
  intro S start step
  refine digits (fun a i => ∀ j, SameRow Q i j → S a j) ?_ ?_ y hy
  · intro a i ha na ab io j ij
    exact start a j ha na ab (am_trans (am_rev ij) io)
  intro q a i j r ih ij div k jk
  exact step q a i k r (ih i am_refl) ((ag_rows w am_refl am_refl jk).mp ij) div

/-- From b^i ≤ g < b^(j+1), compare the outer powers and
    remove one unit from the positive gap between their indices. -/
theorem abc_digits_order (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (bi : rpow_at Q e o b i a) (bj : rpow_at Q e o b j c)
    (bc : am_mul Q e o b c d) (ag : Within Q e o a g) (gd : Smaller Q e o g d) :
    Within Q e o i j := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨k,jk⟩ := plus j e
  have bk := rpow_succ bj jk bc
  have ad := (abc_order w (abc_power_count w hb bk) (abc_power_count w hb bi)).resolve_left
    (fun da => read_no_back w gd (within_trans w da ag))
  obtain ⟨s,hs,ns,is'⟩ := (abc_index_strict w hb eb bi bk).mpr ad
  obtain ⟨t,ht,ts⟩ := (rc_cases hs).resolve_left ns
  obtain ⟨r,it⟩ := plus i t
  have rj := rc_injective w ((rc_add_step w ts it).mp is') jk am_refl
  exact ⟨t,ht,(ag_rows w am_refl am_refl rj).mp it⟩

theorem abc_digits_iff (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (bu : rpow_at Q e o b h u) (bv : am_mul Q e o b u v) :
    AbcDigits Q e o b g h ↔ Within Q e o u g ∧ Smaller Q e o g v := by
  constructor
  · intro digits
    obtain ⟨_,a,c,ba,bc,⟨p,hp,ap⟩,⟨q,hq,nq,gq⟩⟩ := abc_digits_range w hb eb digits
    have au := rpow_unique w ba bu
    have cv := am_congr w bc bv am_refl au
    exact ⟨⟨p,hp,(ag_rows w au am_refl am_refl).mp ap⟩,
      ⟨q,hq,nq,(ag_rows w am_refl am_refl cv).mp gq⟩⟩
  rintro ⟨ug,gv⟩
  obtain ⟨i,digits⟩ := abc_digits_exists w hb eb hg ng
  obtain ⟨_,a,c,ba,bc,ag,gc⟩ := abc_digits_range w hb eb digits
  exact abc_digits_move w digits (count_bound_antisymm w
    (abc_digits_order w hb eb ba bu bv ag gv) (abc_digits_order w hb eb bu ba bc ug gc))

theorem abc_digits_unique (w : rw_marked Q e o f M D P)
    (hb : rc_count Q e o b) (eb : Smaller Q e o e b)
    (d1 : AbcDigits Q e o b g h) (d2 : AbcDigits Q e o b x y)
    (gx : SameRow Q g x) : SameRow Q h y := by
  obtain ⟨_,a,c,ba,bc,⟨p,hp,ap⟩,gc⟩ := abc_digits_range w hb eb d1
  obtain ⟨_,u,v,bu,bv,⟨q,hq,uq⟩,xv⟩ := abc_digits_range w hb eb d2
  have ax : Within Q e o a x := ⟨p,hp,(ag_rows w am_refl am_refl gx).mp ap⟩
  have ug : Within Q e o u g := ⟨q,hq,(ag_rows w am_refl am_refl (am_rev gx)).mp uq⟩
  exact count_bound_antisymm w (abc_digits_order w hb eb ba bu bv ax xv)
    (abc_digits_order w hb eb bu ba bc ug gc)

#print axioms abc_digits_move
#print axioms abc_digits_order
#print axioms abc_digits_iff
#print axioms abc_digits_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
