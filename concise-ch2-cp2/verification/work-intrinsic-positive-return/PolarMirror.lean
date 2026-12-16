import PolarTransport
import PolarHalf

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

/-- A raw label transport is tested twice only on the first axis.
    No linearity, global square law or prescribed phase is supplied. -/
theorem polar_mirror_form (d : Pt F → Pt F) (onto : ∀ x, ∃ y, d y=x)
    (keep : ∀ x y, compactPoint (d x) (d y)=compactPoint x y)
    (axis : (d pe).1=𝟘) (twice : d (d pe)=pe) :
    ∃ a : F, a*a†=𝟙 ∧ ∀ x, d x=(a*x.2,a†*x.1) := by
  let c := (d pe).2
  have iso := polar_transport d onto keep
  have entry : d pe=(𝟘,c) := pair_eq axis rfl
  have norm := iso pe pe
  rw [h_pe,entry] at norm
  change 𝟘*𝟘† + c*c†=𝟙 at norm
  rw [zero_mul,zero_add] at norm
  refine ⟨c†,by rw [cjJ,mulC,norm],?_⟩
  intro x
  have l := iso x (d pe)
  rw [twice,h_pe,entry] at l
  have m := iso x pe
  rw [h_pe,entry] at m
  change (d x).1 = x.1*𝟘† + x.2*c† at l
  change (d x).1*𝟘† + (d x).2*c†=x.1 at m
  rw [cj0,mul_zero,zero_add,mulC] at l
  rw [cj0,mul_zero,zero_add] at m
  refine pair_eq l ?_
  rw [cjJ,←m,mul_left_comm,norm,mul1]

theorem polar_mirror_signs (unit : a*a†=𝟙) :
    let d := fun x : Pt F => (a*x.2,a†*x.1)
    (∀ x, d (d x)=x) ∧ (∀ x y, h (d x) y=h x (d y)) ∧
    (∀ x y, compactPoint (d x) (d y)=compactPoint x y ∧
      negPoint (d x) (d y)=negPoint x y) := by
  intro d
  have twice (x : Pt F) : d (d x)=x := by
    apply pair_eq
    · change a*(a†*x.1) = x.1
      rw [←mulA,unit,one_mul]
    change a†*(a*x.2) = x.2
    rw [←mulA,mulC a†,unit,one_mul]
  have adj (x y : Pt F) : h (d x) y=h x (d y) := by
    dsimp only [d,h]
    fring
  refine ⟨twice,adj,?_⟩
  intro x y
  exact ray_tables ((adj x (d y)).trans (congrArg (h x) (twice y)))

/-- Only the ray of the diagonal and a double image of the first
    mark are specified beyond the transport requirement. -/
theorem polar_mirror_iff (u : F) :
    (∃ d : Pt F → Pt F, (∀ x, ∃ y, d y=x) ∧
      (∀ x y, compactPoint (d x) (d y)=compactPoint x y) ∧
      (d pe).1=𝟘 ∧ d (d pe)=pe ∧
      (d (𝟙,𝟙)).1=u*(d (𝟙,𝟙)).2) ↔ ∃ a : F, a*a†=𝟙 ∧ a*a=u := by
  constructor
  · rintro ⟨d,onto,keep,l,s,m⟩
    obtain ⟨a,n,out⟩ := polar_mirror_form d onto keep l s
    rw [out] at m
    change a*𝟙=u*(a†*𝟙) at m
    rw [mul1,mul1] at m
    refine ⟨a,n,?_⟩
    calc
      _ = a*(u*a†) := congrArg (fun t => a*t) m
      _ = u := by rw [mul_left_comm,n,mul1]
  rintro ⟨a,n,sq⟩
  obtain ⟨twice,_,keep⟩ := polar_mirror_signs n
  refine ⟨fun x => (a*x.2,a†*x.1),fun x => ⟨_,twice x⟩,fun x y => (keep x y).1,
    mul_zero _,twice pe,?_⟩
  change a*𝟙=u*(a†*𝟙)
  rw [mul1,mul1,←sq,mulA,n,mul1]

#print axioms polar_mirror_form
#print axioms polar_mirror_signs
#print axioms polar_mirror_iff
end Concise.FieldModel.PolarLift
