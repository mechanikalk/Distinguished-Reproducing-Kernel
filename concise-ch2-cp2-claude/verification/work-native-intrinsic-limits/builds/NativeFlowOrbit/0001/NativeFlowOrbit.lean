import NativeFlowBase

/-! Transport simultaneous measurements by an action on rows. The
factorization isolates the norm represented by a nonincident pair. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {S : X → X → Prop} {q : X} {sign : Bool}

theorem move_form (act : PairAction Q e f S) (xu : S x u) (yv : S y v) :
    SignedForm Q e f sign x y a ↔ SignedForm Q e f sign u v a :=
  exists_congr fun _ => and_congr (act.pairing xu yv _) Iff.rfl

theorem move_metric (act : PairAction Q e f S) (xu : S x u) (yv : S y v) :
    Metric Q e f sign x y q t ↔ Metric Q e f sign u v q t := by
  have den (d : X) : Denominator Q e f sign x y d ↔ Denominator Q e f sign u v d :=
    exists_congr fun _ => and_congr (move_form act xu xu)
      (exists_congr fun _ => and_congr (move_form act yv yv) Iff.rfl)
  exact exists_congr fun d => and_congr (den d) (exists_congr fun _ => and_congr Iff.rfl
    (exists_congr fun _ => and_congr (move_form act xu yv) Iff.rfl))

def Ratio (Q : X → X → Prop) (e f q t : X) :=
  ∃ w b, Represented Q e f w ∧ Plus Q e f e w b ∧ Times Q e f b t e ∧ Plus Q e f q t e

variable (h : Three Q e f i)
include h

theorem row_to_axis (reach : ReachedStep Q e f i) (x : X) :
    ∃ u S, Radial Q e u ∧ PairAction Q e f S ∧ S x u := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨a,gx⟩ := p.pairing_exists r pr x x
  obtain ⟨u,ru,gu⟩ := (diagonals_iff h).mpr reach x a ((projective_pairing h _ _ _).mpr gx)
  have marks := mark_norms h ((reached_step_iff h).mp reach)
  obtain ⟨S,act,m⟩ := align_rows h marks gx ((projective_pairing h _ _ _).mp gu)
  exact ⟨u,S,ru,act,m⟩

theorem gap_ratio (nu : NormGraph Q e f u a) (nz : Represented Q e f z)
    (add : Plus Q e f a z d) (inv : Times Q e f d r e) (div : Times Q e f a r t)
    (qt : Plus Q e f q t e) (nt : ¬ Origin Q t) : Ratio Q e f q t := by
  obtain ⟨_,p,c,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := c.origin
  have na := (p.factors_nonzero c pr div nt).1
  obtain ⟨v,nv⟩ := nz
  obtain ⟨_,w,_,nw,rw,m⟩ := h.norm_ratio nu (fun zero => na ((norm_origin h nu).mpr zero)) nv
  obtain ⟨b,inc⟩ := p.sum_exists ho (.inl rfl) rw
  obtain ⟨_,ab⟩ := p.product_exists c pr (norm_output nu) inc.1
  have sum := p.left_dist c pr h.no_box inc (p.times_one c (norm_output nu)) m ab
  have prod := h.drawing_comm (show Times Q e f a b d from p.single ho sum add ▸ ab)
  obtain ⟨_,bt⟩ := p.product_exists c pr inc.1 (product_axis div)
  exact ⟨w,b,⟨_,nw⟩,inc,(p.mul_assoc c pr h.no_box prod div inv bt).symm ▸ bt,qt⟩

#print axioms move_metric
#print axioms row_to_axis
#print axioms gap_ratio
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Flow
