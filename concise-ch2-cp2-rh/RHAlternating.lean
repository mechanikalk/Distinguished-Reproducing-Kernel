import RHGramVolume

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

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}

variable {ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop}

/-- A scalar-valued relation on triples of columns. Last-column
    linearity and cyclic symmetry give linearity in all columns.
    Repeated columns give zero. No determinant or basis occurs here. -/
def AlternatingVolume (Q : X → X → Prop) (e o : X)
    (ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop) : Prop :=
  (∀ A B C, hp_axes Q e A → hp_axes Q e B → hp_axes Q e C →
    ∃ r, Aligned Q e r ∧ ν A B C r) ∧
  (∀ {A B C i j}, ν A B C i → ν A B C j → SameRow Q i j) ∧
  (∀ {A B C i}, ν A B C i → ν B C A i) ∧
  (∀ {A B}, hp_axes Q e A → hp_axes Q e B → ν A B A o) ∧
  (∀ {A B C U l i j}, ν A B C i → hp_smul Q e o l C U → am_mul Q e o l i j → ν A B U j) ∧
  (∀ {A B C D U i j k}, ν A B C i → ν A B D j → hp_add Q C D U → IntrinsicSum Q i j k →
    ν A B U k)

theorem volume_unit (w : rw_marked Q e o f M D P) :
    hp_det Q e o (e,o,o) (o,e,o) (o,o,e) e := by
  have z := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨⟨am_unit,am_null w,am_null w⟩,⟨am_null w,am_unit,am_null w⟩,
    ⟨am_null w,am_null w,am_unit⟩,(o,o,e),hp_standard w,
    o,o,e,e,am_zero_left,am_zero_left,am_one_left,(z e).1,(z e).1⟩

theorem det_volume (w : rw_marked Q e o f M D P) :
    AlternatingVolume Q e o (hp_det Q e o) := by
  refine ⟨?_,fun h g => hp_det_unique w h g,fun h => hp_rotate_det w h,?_,?_,?_⟩
  · intro A B C ha hb hc
    obtain ⟨_,vol⟩ := hp_det_total w ha hb hc
    exact ⟨_,hp_det_axis w vol,vol⟩
  · intro A B ha hb
    obtain ⟨_,ab⟩ := hp_total w ha B
    exact ⟨ha,hb,ha,_,ab,hp_dot_annul w ha ab⟩
  · intro A B C U l i j vol cu ij
    obtain ⟨ha,hb,hc,_,ab,dot⟩ := vol
    exact ⟨ha,hb,⟨am_closed w cu.1 hc.1,am_closed w cu.2.1 hc.2.1,
      am_closed w cu.2.2 hc.2.2⟩,_,ab,hp_dot_scale w dot cu ij⟩
  intro A B C D U i j k one two cd ij
  obtain ⟨ha,hb,hc,W,ab,cw⟩ := one
  have hd := two.2.2.1
  obtain ⟨_,dw⟩ := hp_dot_total w hd W
  have dj := hp_dot_move w dw (hp_det_unique w ⟨ha,hb,hd,W,ab,dw⟩ two)
  exact ⟨ha,hb,⟨an_sum_axis w hc.1 hd.1 cd.1,an_sum_axis w hc.2.1 hd.2.1 cd.2.1,
    an_sum_axis w hc.2.2 hd.2.2 cd.2.2⟩,W,ab,hp_dot_left_sum w (hp_wedge_axes w hb ab) cw dj cd ij⟩

/-- Expand the alternating identity at (A+C,B,A+C) to derive the
    exchange of two columns, with no sign convention for a volume input. -/
theorem volume_exchange (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hc : hp_axes Q e C)
    (one : ν A B C i) (two : ν C B A j) : IntrinsicSum Q i j o := by
  obtain ⟨_,single,rot,rep,_,add⟩ := law
  obtain ⟨U,ac⟩ := hp_add_total w A C
  have hu : hp_axes Q e U := ⟨an_sum_axis w ha.1 hc.1 ac.1,
    an_sum_axis w ha.2.1 hc.2.1 ac.2.1,an_sum_axis w ha.2.2 hc.2.2 ac.2.2⟩
  have z := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have a := rot (add (rep ha hb) one ac (z i).1)
  have c := rot (add two (rep hc hb) ac (z j).2)
  obtain ⟨_,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  have eq := single (add a c ac ij) (rot (rep hu hb))
  exact (ag_rows w am_refl am_refl eq).mp ij

/-- An agreement at a single triple includes witnesses for both readings. -/
def VolumeMatch (Q : X → X → Prop) (e o l : X)
    (ν : (X × X × X) → (X × X × X) → (X × X × X) → X → Prop)
    (A B C : X × X × X) : Prop :=
  ∃ i j, hp_det Q e o A B C i ∧ am_mul Q e o l i j ∧ ν A B C j

theorem volume_rotate (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (one : VolumeMatch Q e o l ν A B C) : VolumeMatch Q e o l ν B C A := by
  obtain ⟨_,_,det,mul,v⟩ := one
  exact ⟨_,_,hp_rotate_det w det,mul,law.2.2.1 v⟩

theorem volume_repeat (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (rl : Aligned Q e l) (ha : hp_axes Q e A) (hb : hp_axes Q e B) :
    VolumeMatch Q e o l ν A B A :=
  ⟨o,o,(det_volume w).2.2.2.1 ha hb,am_zero_right w rl,law.2.2.2.1 ha hb⟩

theorem volume_flip (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (one : VolumeMatch Q e o l ν A B C) : VolumeMatch Q e o l ν C B A := by
  obtain ⟨i,j,h,li,v⟩ := one
  have ha := h.1
  have hb := h.2.1
  have hc := h.2.2.1
  obtain ⟨k,d⟩ := hp_det_total w hc hb ha
  obtain ⟨_,_,u⟩ := law.1 C B A hc hb ha
  obtain ⟨_,lk,_⟩ := am_total w (ad_axis w li) k
  have left := volume_exchange w (det_volume w) ha hb hc h d
  have right := volume_exchange w law ha hb hc v u
  have eq := (an_group w).cancel (ag_distrib w left li lk (am_zero_right w (ad_axis w li))) right am_refl
  exact ⟨_,_,d,am_move w lk am_refl am_refl eq,u⟩

#print axioms volume_unit
#print axioms det_volume
#print axioms volume_exchange
#print axioms volume_rotate
#print axioms volume_repeat
#print axioms volume_flip
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
