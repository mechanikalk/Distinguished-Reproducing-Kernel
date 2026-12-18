import RHAlternating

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

theorem volume_add (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (one : VolumeMatch Q e o l ν A B C) (two : VolumeMatch Q e o l ν A B U)
    (cu : hp_add Q C U V) : VolumeMatch Q e o l ν A B V := by
  obtain ⟨i,_,det,li,h⟩ := one
  obtain ⟨j,_,vol,lj,g⟩ := two
  obtain ⟨k,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨_,lk,_⟩ := am_total w (ad_axis w li) k
  exact ⟨_,_,(det_volume w).2.2.2.2.2 det vol cu ij,lk,
    law.2.2.2.2.2 h g cu (ag_distrib w ij li lj lk)⟩

theorem volume_scale (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (one : VolumeMatch Q e o l ν A B C) (cu : hp_smul Q e o k C U) :
    VolumeMatch Q e o l ν A B U := by
  obtain ⟨i,j,vol,li,h⟩ := one
  obtain ⟨z,ki,_⟩ := am_total w (ad_axis w cu.1) i
  obtain ⟨_,kj,_⟩ := am_total w (ad_axis w cu.1) j
  obtain ⟨_,lz,_⟩ := am_total w (ad_axis w li) z
  exact ⟨_,_,(det_volume w).2.2.2.2.1 vol cu ki,
    am_move w lz am_refl am_refl (az_actions w (ap_star_add w) ki lz li kj),
    law.2.2.2.2.1 h cu kj⟩

theorem volume_column (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (one : VolumeMatch Q e o l ν A B (e,o,o))
    (two : VolumeMatch Q e o l ν A B (o,e,o))
    (three : VolumeMatch Q e o l ν A B (o,o,e))
    (hc : hp_axes Q e C) : VolumeMatch Q e o l ν A B C := by
  obtain ⟨ra,rb,rc⟩ := hc
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have a := volume_scale w law one (U:=(C.1,o,o))
    ⟨am_one_right w ra,am_zero_right w ra,am_zero_right w ra⟩
  have b := volume_scale w law two (U:=(o,C.2.1,o))
    ⟨am_zero_right w rb,am_one_right w rb,am_zero_right w rb⟩
  have c := volume_scale w law three (U:=(o,o,C.2.2))
    ⟨am_zero_right w rc,am_zero_right w rc,am_one_right w rc⟩
  have ab := volume_add w law a b (V:=(C.1,C.2.1,o)) ⟨(zero _).2,(zero _).1,(zero _).1⟩
  exact volume_add w law ab c ⟨(zero _).2,(zero _).2,(zero _).1⟩

/-- Repeated columns give zero. One cyclic orbit of the basis has
    value l, the other has the opposite value. Extend along all axes. -/
theorem volume_all (w : rw_marked Q e o f M D P) (law : AlternatingVolume Q e o ν)
    (rl : Aligned Q e l) (unit : ν (e,o,o) (o,e,o) (o,o,e) l)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hc : hp_axes Q e C) :
    VolumeMatch Q e o l ν A B C := by
  have std := volume_unit w
  have r := std.1
  have s := std.2.1
  have t := std.2.2.1
  have abc : VolumeMatch Q e o l ν (e,o,o) (o,e,o) (o,o,e) :=
    ⟨e,l,std,am_one_right w rl,unit⟩
  have bca := volume_rotate w law abc
  have cab := volume_rotate w law bca
  have cba := volume_flip w law abc
  have bac := volume_rotate w law cba
  have acb := volume_rotate w law bac
  have plane {U : X × X × X} (_hu : hp_axes Q e U)
      (p : VolumeMatch Q e o l ν U (e,o,o) C)
      (q : VolumeMatch Q e o l ν U (o,e,o) C)
      (j : VolumeMatch Q e o l ν U (o,o,e) C) :
      VolumeMatch Q e o l ν U B C := by
    exact volume_rotate w law (volume_column w law
      (volume_rotate w law (volume_rotate w law p))
      (volume_rotate w law (volume_rotate w law q))
      (volume_rotate w law (volume_rotate w law j)) hb)
  have rep {U V : X × X × X} (a : hp_axes Q e U) (b : hp_axes Q e V) :=
    volume_repeat w law rl a b
  have same {U V : X × X × X} (a : hp_axes Q e U) (b : hp_axes Q e V) :=
    volume_rotate w law (volume_rotate w law (rep a b))
  have last {U V : X × X × X} (a : hp_axes Q e U) (b : hp_axes Q e V) :=
    volume_rotate w law (rep b a)
  have a := plane r (same r hc)
    (volume_column w law (rep r s) (last r s) abc hc)
    (volume_column w law (rep r t) acb (last r t) hc)
  have b := plane s (volume_column w law (last s r) (rep s r) bac hc)
    (same s hc) (volume_column w law bca (rep s t) (last s t) hc)
  have c := plane t (volume_column w law (last t r) cab (rep t r) hc)
    (volume_column w law cba (last t s) (rep t s) hc) (same t hc)
  exact volume_rotate w law (volume_rotate w law (volume_column w law
    (volume_rotate w law a) (volume_rotate w law b) (volume_rotate w law c) ha))

/-- An arbitrary alternating volume has exactly one scale on the
    recovered axis, determined by a single unit reading. -/
theorem volume_classification (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (law : AlternatingVolume Q e o ν) :
    ∃ l, Aligned Q e l ∧ (∀ k, ν (e,o,o) (o,e,o) (o,o,e) k ↔ k = l) ∧
      ∀ A B C i j, hp_det Q e o A B C i → (ν A B C j ↔ am_mul Q e o l i j) := by
  have std := volume_unit w
  obtain ⟨l,rl,unit⟩ := law.1 _ _ _ std.1 std.2.1 std.2.2.1
  refine ⟨l,rl,fun k => ⟨fun h => pin (rw_exact pin rl) (law.2.1 h unit),?_⟩,?_⟩
  · rintro rfl
    exact unit
  intro A B C i j vol
  obtain ⟨_,b,det,prod,test⟩ := volume_all w law rl unit vol.1 vol.2.1 vol.2.2.1
  have ib := am_move w prod am_refl (hp_det_unique w det vol) am_refl
  constructor
  · intro h
    exact am_move w ib am_refl am_refl (law.2.1 test h)
  intro lij
  have eq := pin (rw_exact pin (am_closed w ib (hp_det_axis w vol)))
    (am_congr w lij ib am_refl am_refl)
  subst j
  exact test

#print axioms volume_add
#print axioms volume_scale
#print axioms volume_column
#print axioms volume_all
#print axioms volume_classification
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
