import PolarExchange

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

/-- Each axis exchange has a representative of the same ray
    action which returns the first mark exactly on its second step. -/
def polar_lift_rule (F : Type) [Fld F] :=
  ∀ d : Pt F → Pt F, (∀ x, ∃ y, d y=x) →
    (∀ x y, compactPoint (d x) (d y)=compactPoint x y) → (d pe).1=𝟘 →
    ∃ g : Pt F → Pt F, (∀ x, ∃ y, g y=x) ∧
      (∀ x y, compactPoint (g x) (g y)=compactPoint x y) ∧
      (∀ x, ∃ a : F, a≠𝟘 ∧ g x=sm a (d x)) ∧ g (g pe)=pe

theorem polar_lift_all (cx : ComplexOverFixed F) (d : Pt F → Pt F)
    (onto : ∀ x, ∃ y, d y=x) (keep : ∀ x y, compactPoint (d x) (d y)=compactPoint x y)
    (axis : (d pe).1=𝟘) :
    ∃ (t : F) (g : Pt F → Pt F), t*t†=𝟙 ∧ (∀ x, g x=sm t (d x)) ∧
      (∀ x, g (g x)=x) ∧ (∀ x y, h (g x) y=h x (g y)) ∧
      (∀ x y, compactPoint (g x) (g y)=compactPoint x y ∧
        negPoint (g x) (g y)=negPoint x y) := by
  obtain ⟨b,c,nb,nc,form⟩ := polar_exchange_form d onto keep axis
  have bc : b*c†*(b*c†)†=𝟙 := by
    calc
      _ = b*b†*(c*c†) := by fring
      _ = 𝟙 := by rw [nb,nc,mul1]
  obtain ⟨a,n,s⟩ := (polar_half_iff F).mpr cx _ bc
  let t := a†*c†
  have norm : t*t†=𝟙 := by
    calc
      _ = a*a†*(c*c†) := by unfold t; fring
      _ = 𝟙 := by rw [n,nc,mul1]
  have l : t*b=a := by
    calc
      _ = b*c†*a† := by unfold t; fring
      _ = a := by rw [←s,mulA,n,mul1]
  have m : t*c=a† := by unfold t; rw [mulA,mulC c†,nc,mul1]
  refine ⟨t,fun x => (a*x.2,a†*x.1),norm,?_,polar_mirror_signs n⟩
  intro x
  rw [form]
  apply pair_eq <;> dsimp only [sm] <;> rw [←mulA]
  · rw [l]
  rw [m]

theorem polar_lift_iff (F : Type) [Fld F] :
    polar_lift_rule F ↔ ComplexOverFixed F := by
  constructor
  · intro rule
    apply (polar_half_iff F).mp
    intro u unit
    obtain ⟨onto,keep,_,axis⟩ := polar_exchange_weight unit (show (𝟙 : F)*𝟙†=𝟙 by rw [cj1,mul1])
    obtain ⟨g,surj,k,along,gg⟩ := rule _ onto keep axis
    obtain ⟨c,_,ec⟩ := along pe
    obtain ⟨a,_,ea⟩ := along (𝟙,𝟙)
    refine (polar_mirror_iff u).mp ⟨g,surj,k,?_,gg,?_⟩
    · rw [ec]
      change c*(u*𝟘)=𝟘
      rw [mul_zero,mul_zero]
    rw [ea]
    change a*(u*𝟙)=u*(a*(𝟙*𝟙))
    rw [mul1,mul1,mul1,mulC]
  intro cx d onto keep axis
  obtain ⟨t,g,n,form,twice,_,signs⟩ := polar_lift_all cx d onto keep axis
  have nt : t≠𝟘 := fun z => one_ne_zero (n.symm.trans (by rw [z,zero_mul]))
  exact ⟨g,fun x => ⟨_,twice x⟩,fun x y => (signs x y).1,
    fun x => ⟨t,nt,form x⟩,twice pe⟩

#print axioms polar_lift_rule
#print axioms polar_lift_all
#print axioms polar_lift_iff
end Concise.FieldModel.PolarLift
