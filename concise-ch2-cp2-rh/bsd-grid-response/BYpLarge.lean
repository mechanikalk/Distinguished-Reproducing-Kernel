import BYpDet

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

/-- If the middle power exceeds twice the square of k, one of the
    three consecutive readings lies outside the signed box of radius k. -/
theorem byp_large (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pow : rpow_at Q e o p i a) (pa : am_mul Q e o p a b) (pb : am_mul Q e o p b c)
    (hk : rc_count Q e o k) (kk : am_mul Q e o k k l) (ll : IntrinsicSum Q l l m)
    (big : ¬ Within Q e o b m) :
    (∃ x, BUCoeff Q e o A B h a x ∧ ¬ Box Q e o x k) ∨
    (∃ x, BUCoeff Q e o A B h b x ∧ ¬ Box Q e o x k) ∨
    ∃ x, BUCoeff Q e o A B h c x ∧ ¬ Box Q e o x k := by
  have law := bu_law w hA hB hh
  have data := bu_data w law
  have ha := bmo_count w hp.1 pow
  have na := bmo_live w hp.2.1 pow
  have hb := count_mul w hp.1 ha pa
  have nb := aq_live w pa hp.2.1 na
  have hc := count_mul w hp.1 hb pb
  have nc := aq_live w pb hp.2.1 nb
  obtain ⟨x,ax⟩ := data.1 a ha na
  obtain ⟨y,by'⟩ := data.1 b hb nb
  obtain ⟨z,cz⟩ := data.1 c hc nc
  rcases bhw_box w (data.2.1 a x ha na ax) hk with bx|large
  case inr => exact .inl ⟨x,ax,large⟩
  rcases bhw_box w (data.2.1 b y hb nb by') hk with by₁|large
  case inr => exact .inr (.inl ⟨y,by',large⟩)
  rcases bhw_box w (data.2.1 c z hc nc cz) hk with bz|large
  case inr => exact .inr (.inr ⟨z,cz,large⟩)
  obtain ⟨_,xz,_⟩ := am_total w (bx_box_axis w bx) z
  obtain ⟨_,yy,_⟩ := am_total w (bx_box_axis w by₁) y
  have det := byp_det w law hp keep pow pa pb ax by' cz xz yy
  exact (big (bk_upper w (bq_box_diff w (bq_box_mul w by₁ by₁ yy kk)
    (bq_box_mul w bx bz xz kk) det ll))).elim

#print axioms byp_large
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
