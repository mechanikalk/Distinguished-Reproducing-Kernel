import AbcFirstLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b g i j l m p u x y W : X}

/-- Agreement of two offsets modulo p·l forces p to divide their
    index gap. A positive gap would already reach the excluded endpoint. -/
theorem abc_fan_count_gap (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (pl : am_mul Q e o p l m) (hi : rc_count Q e o i) (jp : Smaller Q e o j p)
    (hg : rc_count Q e o g) (ig : IntrinsicSum Q i g j)
    (li : am_mul Q e o l i a) (lj : am_mul Q e o l j b)
    (ua : IntrinsicSum Q u a x) (ub : IntrinsicSum Q u b y)
    (xy : CongruentCount Q e o m x y) : SameRow Q i j := by
  obtain ⟨v,hv,lg⟩ := cd_mul w hl hg
  have av := ag_distrib w ig li lg lj
  have xv := an_swap w (az_rotate w (an_swap w av) (an_swap w ua) (an_swap w ub))
  have mv := residue_gap_dvd w (count_mul w hp hl pl) hv xv xy
  have pg := abc_dvd_cancel w nl (aq_comm w pl (cd_axis w hl)) lg mv hp
  rcases hs_row_cases w g o with go|ng
  · exact (rc_add_zero w go).mp ig
  exact (read_no_back w jp (within_trans w (divisor_within w hp ng pg)
    ⟨i,hi,an_swap w ig⟩)).elim

/-- Each index below p gives a lift of the same residue modulo l.
    The target rows representing these lifts must be distinct. -/
theorem abc_fan_count (w : rw_marked Q e o f M D P)
    (hp : rc_count Q e o p) (hl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (pl : am_mul Q e o p l m) (hu : rc_count Q e o u) (R : X → Prop)
    (hits : ∀ y, CongruentCount Q e o l u y → ∃ c, R c ∧ CongruentCount Q e o m c y)
    (bound : AbcAtMost Q e o W (fun c a b => SameRow Q c a ∧ SameRow Q c b ∧ R c)) :
    Within Q e o p W := by
  let T : X → X → X → X → Prop := fun i c _ _ => rc_count Q e o i ∧ Smaller Q e o i p ∧
    ∃ a x, am_mul Q e o l i a ∧ IntrinsicSum Q u a x ∧ CongruentCount Q e o m c x
  refine bound p T hp ?_ ?_
  · intro i hi ip
    obtain ⟨a,_,li⟩ := cd_mul w hl hi
    obtain ⟨x,ua⟩ := (an_group w).reversible.toProbeSum.total u a
    obtain ⟨c,hit,cx⟩ := hits x (residue_add_multiple w hu hl nl hi li ua)
    exact ⟨c,c,c,⟨hi,ip,a,x,li,ua,cx⟩,am_refl,am_refl,hit⟩
  rintro i j c _ _ d _ _ ⟨hi,ip,a,x,li,ua,cx⟩ ⟨hj,jp,b,y,lj,ub,dy⟩ cd _ _
  have hm := count_mul w hp hl pl
  have np : ¬ SameRow Q p o := fun po =>
    read_no_back w ip ⟨i,hi,an_swap w ((rc_add_zero w po).mpr am_refl)⟩
  have eq := residue_of_row w hm (aq_live w pl np nl) (residue_counts w hm cx).1 cd
  have xy := residue_trans w hm (residue_symm cx) (residue_trans w hm eq dy)
  rcases rc_distance w hi hj with ⟨g,hg,ig|jg⟩
  · exact abc_fan_count_gap w hp hl nl pl hi jp hg ig li lj ua ub xy
  exact am_rev (abc_fan_count_gap w hp hl nl pl hj ip hg jg lj li ub ua (residue_symm xy))

#print axioms abc_fan_count_gap
#print axioms abc_fan_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
