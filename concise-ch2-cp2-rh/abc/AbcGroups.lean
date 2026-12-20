import AbcPack

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f l m n s : X}

/-- Generate two products from the same positive factors. At each new
    index the first product takes the corresponding power of the factor
    and the second takes the factor once. -/
def AbcGroups (Q : X → X → Prop) (e o l n s : X) : Prop :=
  ∀ S : X → X → X → Prop,
    (∀ j a b, SameRow Q j o → SameRow Q a e → SameRow Q b e → S j a b) →
    (∀ j k a b c d g u, S j a b → IntrinsicSum Q j e k →
      rc_count Q e o g → (¬ SameRow Q g o) → rpow_at Q e o g k u →
      am_mul Q e o u a c → am_mul Q e o g b d → S k c d) →
    S l n s

/-- When all multiplicities are at most m, the radical itself
    generates the bases whose mth powers are multiples of n. -/
theorem abc_groups_cap_test (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (rad : AbcRadical Q e o n s) (cap : AbcCap Q e o n m) :
    ∀ y z, rc_count Q e o y → rpow_at Q e o y m z →
      (CountDvd Q e o n z ↔ CountDvd Q e o s y) := by
  intro y z hy ym
  constructor
  · intro nz
    refine (rad.2 y hy).mpr ?_
    intro p hp np cover pn
    exact abc_prime_of_power w ((count_image_prime w hp np).mpr cover) hy ym (cd_trans w pn nz)
  intro sy
  obtain ⟨u,_,sm,_⟩ := rpow_total w (cd_axis w rad.1) (rpow_count ym)
  exact cd_trans w ((abc_cap_iff w hn nn rad sm).mp cap) (abc_dvd_power w sy sm ym)

/-- Extract the highest power at each step. The test fixes the second
    product as the extracted base times the radical of the remainder.
    The remainder passes the same test at the preceding index. -/
theorem abc_groups (w : rw_marked Q e o f M D P)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (ml : IntrinsicSum Q m e l)
    (hs : rc_count Q e o s)
    (test : ∀ y z, rc_count Q e o y → rpow_at Q e o y l z →
      (CountDvd Q e o n z ↔ CountDvd Q e o s y)) : AbcGroups Q e o l n s := by
  refine rc_induct (rc_succ hm ml) (fun j => ∀ x y,
    rc_count Q e o x → (¬ SameRow Q x o) → rc_count Q e o y →
    (∀ a b, rc_count Q e o a → rpow_at Q e o a j b →
      (CountDvd Q e o x b ↔ CountDvd Q e o y a)) → AbcGroups Q e o j x y)
    ?_ ?_ n s hn nn hs test
  · intro j jo x y hx _ hy check
    have xe := (check y e hy (rpow_null (cd_axis w hy) jo am_refl)).mpr (cd_self w hy)
    have ye := (check e e (count_one w) (rpow_null (cd_axis w (count_one w)) jo am_refl)).mp xe
    obtain ⟨a,ha,xa⟩ := xe
    obtain ⟨b,hb,yb⟩ := ye
    exact fun _ start _ => start j x y jo (factor_one w hx ha xa).1 (factor_one w hy hb yb).1
  intro j k hj ih jk x y hx nx hy check
  obtain ⟨q,d,a,hq,nq,hd,nd,qk,ad,cap⟩ := abc_extract w hx nx hj jk
  obtain ⟨t,td⟩ := abc_radical_exists w hd nd
  have prev := ih d t hd nd td.1 (abc_groups_cap_test w hd nd td cap)
  obtain ⟨c,hc,qt⟩ := cd_mul w hq td.1
  have hk := rc_succ hj jk
  obtain ⟨v,_,yk,_⟩ := rpow_total w (cd_axis w hy) hk
  have cy := abc_pack_base w hj jk hq nq hd qk ad td qt hy yk
    ((check y v hy yk).mpr (cd_self w hy))
  obtain ⟨b,_,tk,_⟩ := rpow_total w (cd_axis w td.1) hk
  have db := (abc_cap_iff w hd nd td tk).mp (fun p r hp tr =>
    within_trans w (cap p r hp tr) ⟨e,count_one w,jk⟩)
  have ha := abc_power_count w hq qk
  obtain ⟨u,_,ab⟩ := cd_mul w ha (abc_power_count w td.1 tk)
  have yc := (check c u hc ((rpow_product w qt qk tk).mpr ab)).mp
    (abc_dvd_product w (cd_self w ha) db ad ab)
  have qy := am_move w qt am_refl am_refl (cd_antisymm w cy yc)
  exact fun S start step =>
    step j k d t x y q a (prev S start step) jk hq nq qk ad qy

#print axioms AbcGroups
#print axioms abc_groups_cap_test
#print axioms abc_groups
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
