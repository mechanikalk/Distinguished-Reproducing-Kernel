import BClDilationBase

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

/-- Compare the entries at i and d i before taking any sum.
    Distinct positive rows have distinct images under that dilation. -/
theorem bcl_map (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (pos : ∀ j y, rc_count Q e o j → ¬ SameRow Q j o → G j y → rc_count Q e o y)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (step : ∀ i j a b, rc_count Q e o i → ¬ SameRow Q i o → am_mul Q e o d i j →
      F i a → G j b → Within Q e o a b)
    (dn : am_mul Q e o d n m)
    (left : BOScan Q e o F o n x) (right : BOScan Q e o G o m y) :
    Within Q e o x y := by
  refine bmag_pack w (R := am_mul Q e o d) data out pos left right ?_
    (fun _ _ _ _ first second => (am_cancel w nd first second).mpr)
  intro i a hi ni bound ia
  obtain ⟨j,hj,di⟩ := cd_mul w hd hi
  exact ⟨j,hj,aq_live w di nd ni,be_mono w hd bound di dn,di,fun _ => step _ _ _ _ hi ni di ia⟩

/-- Pair the two scans by the same dilation, including the
    multiplicity of each earlier contribution to the second scan. -/
theorem bcl_double (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (out : BOData Q e o G)
    (pos : ∀ j y, rc_count Q e o j → ¬ SameRow Q j o → G j y → rc_count Q e o y)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (step : ∀ i j a b, rc_count Q e o i → ¬ SameRow Q i o → am_mul Q e o d i j →
      F i a → G j b → Within Q e o a b)
    (dn : am_mul Q e o d n m)
    (left : BOTotal Q e o F n x) (right : BOTotal Q e o G m y) :
    Within Q e o x y := by
  exact bcl_map w (bo_sum_data w data) (bo_sum_data w out)
    (fun _ _ _ _ scan => (biv_seen w scan (fun _ _ hi ni _ => pos _ _ hi ni)).1)
    hd nd (fun _ _ _ _ _ _ => bcl_map w data out pos hd nd step) dn left right

/-- Compare an entry with opposite sign after dilation. -/
theorem bcl_pair (w : rw_marked Q e o f M D P)
    (data : BOData Q e o F) (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (flip : BClFlip Q e o F d)
    (hi : rc_count Q e o i) (ni : ¬ SameRow Q i o) (di : am_mul Q e o d i j)
    (ix : BNpPart Q e o F i i x) (iy : BNpPart Q e o (BNpFlip Q o F) i i y)
    (ju : BNpPart Q e o F j j u) (jv : BNpPart Q e o (BNpFlip Q o F) j j v) :
    Within Q e o x v ∧ Within Q e o y u := by
  have hj := count_mul w hd hi di
  have nj := aq_live w di nd ni
  obtain ⟨a,ia⟩ := data.1 i hi ni
  obtain ⟨b,jb⟩ := data.1 j hj nj
  have left := bmag_part w data hi ni ia ix
  have right := bmag_part w data hj nj jb ju
  have neg := bnp_flip w data
  rcases flip i j a b hi ni di ia jb with ⟨z,hz,az,hb,zy⟩|⟨z,hz,bz,ha,xz⟩
  · have xo := left.2 z hz (an_swap w az)
    have zy' := (bmag_part w neg hi ni ⟨a,ia,az⟩ iy).1 hz
    obtain ⟨k,hk,zk⟩ := zy
    exact ⟨⟨v,bnp_count w jv,an_swap w ((rc_add_zero w xo).mpr am_refl)⟩,
      k,hk,(ag_rows w zy' am_refl (right.1 hb)).mp zk⟩
  have zv := (bmag_part w neg hj nj ⟨b,jb,bz⟩ jv).1 hz
  obtain ⟨t,at'⟩ := (an_group w).reversible.onto a o
  have yo := (bmag_part w neg hi ni ⟨a,ia,at'⟩ iy).2 a ha at'
  obtain ⟨k,hk,ak⟩ := xz
  exact ⟨⟨k,hk,(ag_rows w (left.1 ha) am_refl zv).mp ak⟩,
    u,bnp_count w ju,an_swap w ((rc_add_zero w yo).mpr am_refl)⟩

#print axioms bcl_map
#print axioms bcl_double
#print axioms bcl_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
