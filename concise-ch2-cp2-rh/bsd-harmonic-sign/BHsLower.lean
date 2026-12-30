import BCeReturn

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

/-- Each cleared magnitude is already its positive part. Through 2m
    the outer scan includes m copies of the prefix through m, and every
    subsequent term is nonnegative. -/
theorem bhs_lower (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hm : rc_count Q e o m) (mn : IntrinsicSum Q m m q) (qn : Within Q e o q n)
    (hl : rc_count Q e o l)
    (size : BOScan Q e o (BNpPart Q e o (BSmSize Q e o G) l) o m b)
    (hu : rc_count Q e o u) (ub : Within Q e o u b)
    (mean : BOTotal Q e o (BSpSlice Q e o (BSmSize Q e o G) l) n a)
    (mu : am_mul Q e o m u r) : rc_count Q e o a ∧ Within Q e o r a := by
  have part : ∀ i x, BSpSlice Q e o (BSmSize Q e o G) l i x →
      BNpPart Q e o (BSmSize Q e o G) l i x := by
    rintro i x ⟨j,y,hj,ij,entry,jy⟩
    exact .inr ⟨j,y,hj,ij,entry,.inl ⟨entry.1,jy⟩⟩
  have total : BOTotal Q e o (BNpPart Q e o (BSmSize Q e o G) l) n a :=
    bsx_scan (F:=BOScan Q e o (BSpSlice Q e o (BSmSize Q e o G) l) o)
      (G:=BOScan Q e o (BNpPart Q e o (BSmSize Q e o G) l) o)
      (fun _ _ scan => bsx_scan part scan) mean
  have src := bnp_part w (bmag_size_data w data) hl
  have pos : ∀ i x, rc_count Q e o i → ¬ SameRow Q i o →
      BNpPart Q e o (BSmSize Q e o G) l i x → rc_count Q e o x :=
    fun _ _ _ _ => bnp_count w
  have hq := count_add w hm hm mn
  have hn : rc_count Q e o n := by
    obtain ⟨d,hd,qd⟩ := qn
    exact count_add w hq hd qd
  have sums := bo_sum_data w src
  obtain ⟨v,early⟩ := bo_exists w sums (rc_null am_refl) hq
  have va := (bsz_flat_mono w sums (fun _ _ hi _ scan =>
    (bsz_flat_mono w src pos hi hi (bo_inside w) scan scan).1) hq hn qn early total).2
  obtain ⟨z,_,mb⟩ := cd_mul w hm (bsz_flat_mono w src pos hm hm (bo_inside w) size size).1
  have zv := bcl_floor w src pos hm mn size early mb
  obtain ⟨t,ht,rt⟩ := within_trans w (be_mono w hm ub mu mb) (within_trans w zv va)
  exact ⟨count_add w (count_mul w hm hu mu) ht rt,t,ht,rt⟩

#print axioms bhs_lower
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
