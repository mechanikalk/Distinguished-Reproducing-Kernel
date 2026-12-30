import BYsModel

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- Use the actual stride and the same coefficient after moving the
    magnitude inside both prefix sums. -/
theorem byt_stride (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (sum : BKAt Q e o G n p u) :
    ∃ v, BKAt Q e o (BSmSize Q e o G) n p v ∧ Box Q e o u v := by
  refine ben_scan_bound (F := BOScan Q e o (BKStride Q e o G p) o)
    (H := BOScan Q e o (BKStride Q e o (BSmSize Q e o G) p) o) w ?_ sum
  intro i x _ _ read
  refine ben_scan_bound (F := BKStride Q e o G p)
    (H := BKStride Q e o (BSmSize Q e o G) p) w ?_ read
  rintro j y hj nj (⟨d,hd,pd,dy⟩|⟨miss,yo⟩)
  · have nd := fun (eq : SameRow Q d o) => nj ((am_zero w pd).mpr (.inr eq))
    rcases data.2.1 d y hd nd dy with hy|⟨b,hb,by'⟩
    · exact ⟨y,.inl ⟨d,hd,pd,hy,y,dy,.inl am_refl⟩,be_self w hy⟩
    exact ⟨b,.inl ⟨d,hd,pd,hb,y,dy,.inr by'⟩,b,hb,bo_inside w,.inr by'⟩
  exact ⟨o,.inr ⟨miss,am_refl⟩,o,rc_null am_refl,bo_inside w,.inl yo⟩

/-- Each absolute prime contribution is bounded by the corresponding
    term on the magnitude row. The prime weight is unchanged. -/
theorem byt_major (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (pos : ∀ p a, rc_count Q e o p → ¬ SameRow Q p o → W p a → rc_count Q e o a)
    (read : BOScan Q e o (BSmSize Q e o (BLAt Q e o G W n)) o n u) :
    ∃ v, BOScan Q e o (BLAt Q e o (BSmSize Q e o G) W n) o n v ∧ Box Q e o u v := by
  refine ben_scan_bound w ?_ read
  rintro p x hp np ⟨hx,y,⟨a,b,pa,sum,ab⟩,sign⟩
  have ha := pos p a hp np pa
  obtain ⟨c,raw,cost⟩ := byt_stride w data sum
  obtain ⟨d,ac,_⟩ := am_total w (cd_axis w ha) c
  have bound := bq_box_mul w (be_self w ha) cost ab ac
  refine ⟨d,⟨a,c,pa,raw,ac⟩,?_⟩
  rcases sign with yx|xy
  · exact bo_box w yx bound
  exact be_neg w (an_swap w xy) bound

#print axioms byt_stride
#print axioms byt_major
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
