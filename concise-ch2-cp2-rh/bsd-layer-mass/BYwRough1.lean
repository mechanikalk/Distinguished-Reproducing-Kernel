import BYwRough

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
variable {L : X}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- At d n the cancellation of the original double total covers
    the absolute double total through n on indices coprime to d.
    Only the sign at d is required, with no condition on its powers. -/
theorem byw_rough_cover (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : G d x) (negative : Smaller Q e o x o)
    (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o) (dn : am_mul Q e o d n m)
    (cost : BOTotal Q e o (BSmSize Q e o (BSpRough Q e o d G)) n a)
    (loss : BClLoss Q e o G m b y c) :
    Within Q e o a c := by
  have rough := bsp_rough_data w data hd nd
  have hm := count_mul w hd hn dn
  have nm := aq_live w dn nd nn
  have le := divisor_within w hn nm ⟨d,hd,aq_comm w dn (cd_axis w hn)⟩
  have up := bmag_part_data w data
  have down := bmag_part_data w (bnp_flip w data)
  have pos := bmag_part_data w rough
  have neg := bmag_part_data w (bnp_flip w rough)
  obtain ⟨u,left⟩ := (bo_sum_data w (bo_sum_data w pos)).1 n hn nn
  obtain ⟨v,right⟩ := (bo_sum_data w (bo_sum_data w neg)).1 n hn nn
  obtain ⟨s,t,first,last,sign⟩ := byw_lesser w data hm nm loss
  have uv := (bcl_parts w rough left right cost).1
  rcases sign with ⟨_,ss⟩|⟨_,tt⟩
  · have us : Within Q e o u s := by
      refine bng_keep w rough data ?_ hn hm le left first
      rintro _ _ (⟨_,xo⟩|⟨_,ix⟩)
      · exact .inl xo
      exact .inr ix
    have vs : Within Q e o v s := by
      refine bcl_double w neg up (fun _ _ _ _ => bnp_count w) hd nd ?_ dn right first
      intro j k l q hj nj dj jl kq
      obtain ⟨_,jp⟩ := pos.1 j hj nj
      obtain ⟨_,kv⟩ := down.1 k (count_mul w hd hj dj) (aq_live w dj nd nj)
      exact (bng_opposite w data unit fac hd nd dx negative hj nj dj jp jl kq kv).2
    exact bds_harmonic_add w us vs uv ss
  have ut : Within Q e o u t := by
    refine bcl_double w pos down (fun _ _ _ _ => bnp_count w) hd nd ?_ dn left last
    intro j k l q hj nj dj jl kq
    obtain ⟨_,jv⟩ := neg.1 j hj nj
    obtain ⟨_,kp⟩ := up.1 k (count_mul w hd hj dj) (aq_live w dj nd nj)
    exact (bng_opposite w data unit fac hd nd dx negative hj nj dj jl jv kp kq).1
  have vt : Within Q e o v t := by
    refine bng_keep w (bnp_flip w rough) (bnp_flip w data) ?_ hn hm le right last
    rintro j l ⟨q,⟨_,qo⟩|⟨_,jq⟩,ql⟩
    · exact .inl ((rc_add_zero w qo).mp (an_swap w ql))
    exact .inr ⟨q,jq,ql⟩
  exact bds_harmonic_add w ut vt uv tt

/-- At any depth, a negative coefficient at d makes the loss at d m cover the
    magnitude total through m restricted to indices coprime to d.
    When m = d g i, a square bound m² ≤ g times that total gives
    the integral slope i at d m. -/
theorem byw_rough_slope (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (unit : G e e) (fac : BBFactors Q e o G)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (dx : G d x) (neg : Smaller Q e o x o)
    (hg : rc_count Q e o g) (ng : ¬ SameRow Q g o)
    (hi : rc_count Q e o i) (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (dg : am_mul Q e o d g u) (ui : am_mul Q e o u i m) (dm : am_mul Q e o d m N)
    (cost : BOTotal Q e o (BSmSize Q e o (BSpRough Q e o d G)) m y)
    (mm : am_mul Q e o m m z) (gy : am_mul Q e o g y t) (zt : Within Q e o z t)
    (loss : BClLoss Q e o G N a j c)
    (iN : am_mul Q e o i N s) : Within Q e o s c := by
  have yc := byw_rough_cover w data unit fac
    hd nd dx neg hm nm dm cost loss
  obtain ⟨l,_,di⟩ := cd_mul w hd hi
  have gl := bhc_assoc w (aq_comm w dg (cd_axis w hg)) di ui
  have lm := am_compose w (aq_comm w di (cd_axis w hi)) dm iN
  have gs := bhc_assoc w gl lm mm
  obtain ⟨r,_,gc⟩ := cd_mul w hg loss.2.2.1
  exact be_order w hg ng (count_mul w hi (count_mul w hd hm dm) iN) loss.2.2.1
    gs gc (within_trans w zt (be_mono w hg yc gy gc))

#print axioms byw_rough_cover
#print axioms byw_rough_slope
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
