import ReadingFixed

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- For x = s + d, the product x(s+s) equals x² plus the gap
   between the two squares s² and d². This is a live represented
   norm whenever x is nonzero and the gap is represented. -/
theorem reading_sign_gap (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (m₀ : Mobile Q e f i) (ax : Adjoint Q e f x x) (nx : ¬ Origin Q x)
    (rs : Continuity.SignedRatio Q e s) (sum : Plus Q e f s d x)
    (ss : Times Q e f s s a) (dd : Times Q e f d d b)
    (le : NormBelow Q e f b a) : NormSign Q e f x := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have rd := (product_axes dd).1
  have sr := sr_axis m₀ rs
  obtain ⟨_,twice⟩ := ops.sum_exists p.origin sr sr
  obtain ⟨_,mul⟩ := p.product ax.1 twice.1
  obtain ⟨_,xs⟩ := p.product ax.1 sr
  obtain ⟨_,ds⟩ := p.product rd sr
  obtain ⟨_,xd⟩ := p.product ax.1 rd
  obtain ⟨_,xx⟩ := p.product ax.1 ax.1
  have dbl := p.left_dist twice xs xs mul
  have left := p.right_dist sum ss ds xs
  have right := p.left_dist sum ds dd (ab xd)
  have norm := p.left_dist sum xs xd xx
  obtain ⟨_,sn⟩ := ops.sum_exists p.origin (product_axis xs) (product_axis dd)
  have da := ops.commute p.origin (add_chain p left right sn)
  obtain ⟨_,un⟩ := ops.sum_exists p.origin (product_axis mul) (product_axis dd)
  obtain ⟨_,ka⟩ := ops.sum_exists p.origin (product_axis xx) (product_axis ss)
  have top := p.plus_assoc norm da ka (add_chain p dbl sn un) ▸ ka
  obtain ⟨_,sg,ng⟩ := le
  obtain ⟨_,g⟩ := ops.sum_exists p.origin (product_axis xx)
    ((p.incidence.projective_plus p.moves _ _ _).mpr ng).2.1
  have total := add_chain p ng (ops.commute p.origin g) (ops.commute p.origin top)
  have gu := ops.cancel p.origin total (ops.commute p.origin un) ▸ g
  have sq : SquareValue Q e f _ := ⟨_,_,ax,xx⟩
  exact norm_multiplier p h.anchor ab m₀ (sr_add m₀ rs rs twice) mul
    (square_sum p h.anchor sq sg gu) (norm_sum_live p sq sg (p.product_nonzero nx nx xx) gu)

theorem reading_sign_ball (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (m₀ : Mobile Q e f i) (ax : Adjoint Q e f x x)
    (rs : Continuity.SignedRatio Q e s) (pt : Flow.Positive Q e t)
    (ball : Flow.Ball Q e s x t) : Flow.Ball Q e s o t ∨ NormSign Q e f x := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have sr := sr_axis m₀ rs
  obtain ⟨_,ss⟩ := p.product sr sr
  rcases norm_ratio_cut m₀ ⟨_,sr_fixed m₀ rs,ss⟩ (sr_square m₀ rs ss) pt with bs|⟨l,pl,gap⟩
  · exact .inl (ball_from m₀ (ops.commute p.origin (ops.plus_zero sr p.origin)) bs)
  right
  rcases p.split ax.1 with z|nx
  · exact norm_zero p z
  obtain ⟨_,sum,bd⟩ := (Continuity.ball_iff m₀ sr pt).mp (ball_reverse m₀ pt ball)
  obtain ⟨_,_,adj,dd,le⟩ := norm_bound p h.anchor ab bd
  have fixed := norm_fixed_gap p ((conjugate_iff p h.anchor).mp (sr_fixed m₀ rs)) ax sum
  obtain rfl := adjoint_unique p adj fixed
  exact reading_sign_gap h ab m₀ ax nx rs sum ss dd (norm_trans p h.anchor le
    ⟨l,norm_represented p h.anchor (pos_rep m₀ pl),gap⟩)

theorem determines_sign (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (m₀ : Mobile Q e f i) (ax : Adjoint Q e f x x) (det : Determines Q e x) :
    ¬ ¬ NormSign Q e f x := by
  intro no
  have eq := det o (zero_axis h.spine.origin)
    (fun _ _ rs pt ball => (reading_sign_ball h ab m₀ ax rs pt ball).resolve_right no)
  exact no (norm_zero h.spine (eq ▸ h.spine.origin))

#print axioms reading_sign_gap
#print axioms reading_sign_ball
#print axioms determines_sign

end Readings
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
