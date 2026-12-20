import AbcWordLength

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f B W a b d i k l m n p s t u v x y z : X}

/-- Write the two columns consecutively. Their degrees sum to at most d.
    Allow the unused places in the initial bound so that the final
    exponent is exactly d + 4l + 1. -/
theorem abc_word_pair (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B) (hl : rc_count Q e o l)
    (one : AbcLayout Q e o B l a s u x) (other : AbcLayout Q e o B l b t v y)
    (xy : IntrinsicSum Q x y z) (zd : Within Q e o z d) (db : Smaller Q e o d B)
    (dd : IntrinsicSum Q l l m) (mm : IntrinsicSum Q m m n)
    (dn : IntrinsicSum Q d n p) (pk : IntrinsicSum Q p e k)
    (bw : rpow_at Q e o B k W) (hi : rc_count Q e o i) (ib : Smaller Q e o i B) :
    ∃ j, rc_count Q e o j ∧ Smaller Q e o j W ∧
      ∃ r, AbcWord Q e o B l a i r ∧ AbcWord Q e o B l b r j := by
  obtain ⟨_,bx,_⟩ := (abc_layout_bounds w hB eB one).2.1.2
  obtain ⟨_,by',_⟩ := (abc_layout_bounds w hB eB other).2.1.2
  have hx := rpow_count bx
  have hy := rpow_count by'
  obtain ⟨g,hg,zg⟩ := zd
  have zB := (abc_slot_split w hB (count_add w hx hy xy) hg zg db).1
  obtain ⟨xB,yB⟩ := abc_slot_split w hB hx hy xy zB
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨q,ge⟩ := plus g e
  have hq := rc_succ hg ge
  obtain ⟨U,_,bU,_⟩ := rpow_total w (cd_axis w hB) hq
  have BU := (abc_index_order w hB eB (rpow_one w (cd_axis w hB)) bU).mp
    ⟨g,hg,an_swap w ge⟩
  have iU := (abc_order w (abc_power_count w hB bU) hi).resolve_left
    (fun Ui => read_no_back w ib (within_trans w BU Ui))
  obtain ⟨A,qx⟩ := plus q x
  obtain ⟨C,Al⟩ := plus A l
  obtain ⟨E,Cl⟩ := plus C l
  have hE := count_add w (count_add w (count_add w hq hx qx) hl Al) hl Cl
  obtain ⟨V,_,bV,_⟩ := rpow_total w (cd_axis w hB) hE
  obtain ⟨r,hr,rV,left⟩ := abc_word_length w hB eB one xB hi iU bU qx Al Cl bV
  obtain ⟨G,Ey⟩ := plus E y
  obtain ⟨H,Gl⟩ := plus G l
  obtain ⟨D',de⟩ := plus d e
  have zq := az_rotate w zg ge de
  have yA := az_rotate w (an_swap w xy) (an_swap w qx) zq
  have Am := az_rotate w Al dd Cl
  have mD := az_rotate w (an_swap w Am) (an_swap w yA) Ey
  have nD := az_rotate w (an_swap w dn) de pk
  have mG := az_rotate w mm mD nD
  have lH := az_rotate w dd (an_swap w Gl) mG
  obtain ⟨j,hj,jW,right⟩ :=
    abc_word_length w hB eB other yB hr rV bV Ey Gl (an_swap w lH) bw
  exact ⟨j,hj,jW,r,left,right⟩

#print axioms abc_word_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
