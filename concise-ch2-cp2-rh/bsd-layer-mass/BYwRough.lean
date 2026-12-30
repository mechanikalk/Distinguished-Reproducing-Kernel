import BYvModel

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

/-- At any cut the smaller sign total gives exactly half the loss,
    including when the two totals agree. -/
theorem byw_lesser (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (loss : BClLoss Q e o G m a x c) :
    ∃ u v, BOTotal Q e o (fun j z => BNpPart Q e o G j j z) m u ∧
      BOTotal Q e o (fun j z => BNpPart Q e o (BNpFlip Q o G) j j z) m v ∧
      ((Within Q e o u v ∧ IntrinsicSum Q u u c) ∨
       (Within Q e o v u ∧ IntrinsicSum Q v v c)) := by
  obtain ⟨u,left⟩ := (bo_sum_data w (bo_sum_data w (bmag_part_data w data))).1 m hm nm
  obtain ⟨v,right⟩ :=
    (bo_sum_data w (bo_sum_data w (bmag_part_data w (bnp_flip w data)))).1 m hm nm
  refine ⟨u,v,left,right,?_⟩
  obtain ⟨cost,abs,_,xc⟩ := loss
  obtain ⟨uv,signed⟩ := bcl_parts w data left right cost
  obtain ⟨hx,s,read,sign⟩ := abs
  have sv := signed s read
  have plus := (an_group w).reversible.toProbeSum.total
  rcases sign with sx|xs
  · obtain ⟨d,vv⟩ := plus v v
    have dc := (an_group w).cancel
      ((ag_rows w sx am_refl am_refl).mp (az_rotate w sv vv uv)) xc am_refl
    exact .inr ⟨⟨x,hx,an_swap w ((ag_rows w sx am_refl am_refl).mp sv)⟩,
      (ag_rows w am_refl am_refl dc).mp vv⟩
  obtain ⟨d,uu⟩ := plus u u
  have xu := az_rotate w xs sv ((an_group w).reversible.toProbeSum.zero (ra_origin w) v).1
  have dc := (an_group w).cancel (az_rotate w xu uu (an_swap w uv)) xc am_refl
  exact .inl ⟨⟨x,hx,an_swap w xu⟩,(ag_rows w am_refl am_refl dc).mp uu⟩

/-- The cancelled amount per endpoint cannot decrease. The lesser
    sign can switch between the two endpoints. -/
theorem byw_rough_rate (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G)
    (hl : rc_count Q e o l) (hn : rc_count Q e o n) (nn : ¬ SameRow Q n o)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o) (le : Within Q e o n m)
    (old : BClLoss Q e o G n a p t) (loss : BClLoss Q e o G m b q c)
    (ln : am_mul Q e o l n x) (lm : am_mul Q e o l m y)
    (xt : Within Q e o x t) : Within Q e o y c := by
  obtain ⟨u,v,left,right,first⟩ := byw_lesser w data hn nn old
  obtain ⟨r,s,more,last,final⟩ := byw_lesser w data hm nm loss
  have half : ∃ j, Within Q e o j u ∧ Within Q e o j v ∧ IntrinsicSum Q j j t := by
    rcases first with ⟨uv,uu⟩|⟨vu,vv⟩
    · exact ⟨u,bo_inside w,uv,uu⟩
    exact ⟨v,vu,bo_inside w,vv⟩
  obtain ⟨j,ju,jv,jj⟩ := half
  rcases final with ⟨_,rr⟩|⟨_,ss⟩
  · exact bng_sign_rate w (bmag_part_data w data) (fun _ _ _ _ => bnp_count w)
      hl hn nn hm le left more ju jj rr ln lm xt
  exact bng_sign_rate w (bmag_part_data w (bnp_flip w data)) (fun _ _ _ _ => bnp_count w)
    hl hn nn hm le right last jv jj ss ln lm xt

#print axioms byw_lesser
#print axioms byw_rough_rate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
