import PolarMirror

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PolarLift
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open NativeIncidencePlane (Radial Grid Origin Plus Times)
open PhaseGrowth FrameBridge Rows RowsGraph EventFrame
open Probes (Entries)
open ClaudeModel.CycleForms ClaudeModel.SixPhase

variable {F : Type} [Fld F] {a b c u t w z : F} {x y : Pt F}

/-- Every transport taking the first mark to the other axis is
    a weighted exchange. The two weights are initially independent. -/
theorem polar_exchange_form (d : Pt F → Pt F) (onto : ∀ x, ∃ y, d y=x)
    (keep : ∀ x y, compactPoint (d x) (d y)=compactPoint x y)
    (axis : (d pe).1=𝟘) :
    ∃ b c : F, b*b†=𝟙 ∧ c*c†=𝟙 ∧ ∀ x, d x=(b*x.2,c*x.1) := by
  let c := (d pe).2
  let b := (d pf).1
  have iso := polar_transport d onto keep
  have ec : d pe=(𝟘,c) := pair_eq axis rfl
  have norm := iso pe pe
  rw [h_pe,ec] at norm
  change 𝟘*𝟘† + c*c†=𝟙 at norm
  rw [zero_mul,zero_add] at norm
  have snd (x : Pt F) : (d x).2=c*x.1 := by
    have m := iso x pe
    rw [h_pe,ec] at m
    change (d x).1*𝟘† + (d x).2*c†=x.1 at m
    rw [cj0,mul_zero,zero_add] at m
    rw [←m,mul_left_comm,norm,mul1]
  have fb : d pf=(b,𝟘) := pair_eq rfl ((snd pf).trans (mul_zero _))
  have nb := iso pf pf
  rw [h_pf,fb] at nb
  change b*b†+𝟘*𝟘†=𝟙 at nb
  rw [zero_mul,add0] at nb
  refine ⟨b,c,nb,norm,?_⟩
  intro x
  have l := iso x pf
  rw [h_pf,fb] at l
  change (d x).1*b†+(d x).2*𝟘†=x.2 at l
  rw [cj0,mul_zero,add0] at l
  refine pair_eq ?_ (snd x)
  rw [←l,mul_left_comm,nb,mul1]

theorem polar_exchange_weight (nb : b*b†=𝟙) (nc : c*c†=𝟙) :
    let d := fun x : Pt F => (b*x.2,c*x.1)
    (∀ x, ∃ y, d y=x) ∧ (∀ x y, compactPoint (d x) (d y)=compactPoint x y) ∧
      (∀ x, d (d x)=sm (b*c) x) ∧ (d pe).1=𝟘 := by
  intro d
  refine ⟨?_,?_,?_,mul_zero _⟩
  · intro x
    exact ⟨(c†*x.2,b†*x.1),pair_eq (by dsimp only [d]; rw [←mulA,nb,one_mul])
      (by dsimp only [d]; rw [←mulA,nc,one_mul])⟩
  · intro x y
    have iso : h (d x) (d y)=h x y := by
      calc
        _ = b*b†*(x.2*y.2†)+c*c†*(x.1*y.1†) := by dsimp only [d,h]; fring
        _ = h x y := by rw [nb,nc,one_mul,one_mul,addC]; rfl
    exact (ray_tables iso).1
  intro x
  apply pair_eq <;> dsimp only [d,sm] <;> fring

#print axioms polar_exchange_form
#print axioms polar_exchange_weight
end Concise.FieldModel.PolarLift
