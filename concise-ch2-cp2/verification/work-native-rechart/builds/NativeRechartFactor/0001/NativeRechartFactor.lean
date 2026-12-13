import NativeRechartLocal

/-! Measure the displacement of a row by the central map carrying the shifted row back to the original. The stationary empty row fixes the unit and contact fixes zero. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def RowFactor (Q : X → X → Prop) (e f o x y a : X) :=
  (Origin Q x ∧ a=e) ∨ (Q x y ∧ a=o) ∨
    (¬ Origin Q x ∧ ∃ u, RowChart Q e f o x y u ∧ PointScale Q e o a u x)

variable (p : Spine Q e f o)
include p

theorem point_origin_split (x : X) : Origin Q x ∨ ¬ Origin Q x := by
  obtain ⟨_,_,g⟩ := p.cover x
  have t (h : Origin Q x) := p.incidence.coords p.moves g (p.row_zero (zero_axis p.origin))
    (fun w => ⟨fun k => (h _ k).elim,fun k => (p.origin _ k).elim⟩)
  rcases p.split g.1 with l|l
  · rcases p.split g.2.1 with r|r
    · obtain rfl := p.pin l
      obtain rfl := p.pin r
      exact .inl (fun w k => p.origin w ((p.labels g (p.row_zero (zero_axis p.origin)) w).mp k))
    exact .inr (fun h => r ((t h).2.symm ▸ p.origin))
  exact .inr (fun h => l ((t h).1.symm ▸ p.origin))

theorem row_factor (anc : Anchor Q e) (x y a : X) :
    RowFactor Q e f o x y a ↔ Projective.form Q e true x y a := by
  obtain ⟨b,rb,h,u⟩ := form_value p true x y
  have pole := contact_level p anc h
  constructor
  · rintro (⟨n,rfl⟩|⟨k,rfl⟩|⟨nx,v,r,t⟩)
    · obtain rfl := p.pin n
      exact origin_form p y
    · exact pole.mp k ▸ h
    have nv : ¬ Origin Q v := by
      intro hv
      apply nx
      intro w k
      obtain ⟨_,_,s⟩ := r w
      exact hv _ (s.mp k)
    exact fixed_scale p nv (row_scaled p anc h r).2 ((point_scale p _ _ _).mp t) ▸ h
  intro l
  obtain rfl := u a l
  rcases point_origin_split p x with n|n
  · obtain rfl := p.pin n
    exact .inl ⟨p.origin,(u _ (origin_form p y)).symm⟩
  rcases p.split rb with nb|nb
  · exact .inr (.inl ⟨pole.mpr (p.pin nb),p.pin nb⟩)
  obtain ⟨v,r⟩ := (row_domain p anc x y).mpr (fun k => nb ((pole.mp k).symm ▸ p.origin))
  exact .inr (.inr ⟨n,v,r,(point_scale p _ _ _).mpr (row_scaled p anc h r).2⟩)

#print axioms RowFactor
#print axioms point_origin_split
#print axioms row_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
