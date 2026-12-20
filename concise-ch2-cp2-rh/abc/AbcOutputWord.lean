import AbcSlopeLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f B W a b d g h j k l m n p s t u v x y z : X}

/-- Begin with a label of degree g. Add the unused part of the degree
    budget to its initial bound, then append the two columns in order. -/
theorem abc_output_word (w : rw_marked Q e o f M D P)
    (hB : rc_count Q e o B) (eB : Smaller Q e o e B) (hl : rc_count Q e o l)
    (one : AbcLayout Q e o B l a s u x) (other : AbcLayout Q e o B l b t v y)
    (hj : rc_count Q e o j) (digits : AbcDigits Q e o B j g)
    (xy : IntrinsicSum Q x y z) (gz : IntrinsicSum Q g z h)
    (hd : Within Q e o h d) (db : Smaller Q e o d B)
    (dd : IntrinsicSum Q l l m) (mm : IntrinsicSum Q m m n)
    (dn : IntrinsicSum Q d n p) (pk : IntrinsicSum Q p e k)
    (bw : rpow_at Q e o B k W) :
    ∃ i, rc_count Q e o i ∧ Smaller Q e o i W ∧
      ∃ r, AbcWord Q e o B l a j r ∧ AbcWord Q e o B l b r i := by
  obtain ⟨_,bx,_⟩ := (abc_layout_bounds w hB eB one).2.1.2
  obtain ⟨_,by',_⟩ := (abc_layout_bounds w hB eB other).2.1.2
  have hx := rpow_count bx
  have hy := rpow_count by'
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨hg,S,T,bg,BS,_,jT⟩ := abc_digits_range w hB eB digits
  obtain ⟨c,hc,hd'⟩ := hd
  obtain ⟨F,gc⟩ := plus g c
  have hF := count_add w hg hc gc
  have zF := az_rotate w (an_swap w gz) gc hd'
  have zB := (abc_slot_split w hB (count_add w hx hy xy) hF zF db).1
  obtain ⟨xB,yB⟩ := abc_slot_split w hB hx hy xy zB
  obtain ⟨L,ge⟩ := plus g e
  obtain ⟨q,Fe⟩ := plus F e
  have hq := rc_succ hF Fe
  obtain ⟨U,_,bU,_⟩ := rpow_total w (cd_axis w hB) hq
  have TU := (abc_index_order w hB eB (rpow_succ bg ge BS) bU).mp
    ⟨c,hc,an_swap w (az_rotate w (an_swap w gc) ge Fe)⟩
  have jU := (abc_order w (abc_power_count w hB bU) hj).resolve_left
    (fun Uj => read_no_back w jT (within_trans w TU Uj))
  obtain ⟨A,qx⟩ := plus q x
  obtain ⟨C,Al⟩ := plus A l
  obtain ⟨E,Cl⟩ := plus C l
  have hE := count_add w (count_add w (count_add w hq hx qx) hl Al) hl Cl
  obtain ⟨V,_,bV,_⟩ := rpow_total w (cd_axis w hB) hE
  obtain ⟨r,hr,rV,left⟩ := abc_word_length w hB eB one xB hj jU bU qx Al Cl bV
  obtain ⟨G,Ey⟩ := plus E y
  obtain ⟨H,Gl⟩ := plus G l
  obtain ⟨D',de⟩ := plus d e
  have zq := az_rotate w zF Fe de
  have yA := az_rotate w (an_swap w xy) (an_swap w qx) zq
  have Am := az_rotate w Al dd Cl
  have mD := az_rotate w (an_swap w Am) (an_swap w yA) Ey
  have nD := az_rotate w (an_swap w dn) de pk
  have mG := az_rotate w mm mD nD
  have lH := az_rotate w dd (an_swap w Gl) mG
  obtain ⟨i,hi,iW,right⟩ :=
    abc_word_length w hB eB other yB hr rV bV Ey Gl (an_swap w lH) bw
  exact ⟨i,hi,iW,r,left,right⟩

#print axioms abc_output_word
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
