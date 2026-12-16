import PencilCycle

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {A : (Pt F → F) → F} {B : (P3 F → F) → F}

/-- Affine evaluation at parameter t, taking x at +1 and y at -1. -/
def pointOn (x y : Pt F) (t : F) : Pt F :=
  sm (inv two) (ad (sm (𝟙+t) x) (sm (𝟙 + -t) y))

theorem edge_ends (x y : Pt F) : pointOn x y 𝟙 = x ∧ pointOn x y (-𝟙) = y := by
  have scale (x : Pt F) : sm (inv two) (sm two x) = x :=
    pair_eq (inv_cancel (mulI two_ne) _) (inv_cancel (mulI two_ne) _)
  constructor
  · refine Eq.trans ?_ (scale x)
    unfold pointOn
    exact congrArg (sm (inv two)) (pair_eq (by xring [ad,sm,two]) (by xring [ad,sm,two]))
  refine Eq.trans ?_ (scale y)
  unfold pointOn
  exact congrArg (sm (inv two)) (pair_eq (by xring [ad,sm,two]) (by xring [ad,sm,two]))

/-- Uniqueness among affine parametrizations with these endpoints. -/
theorem edge_affine (u v : Pt F) (t : F) :
    pointOn (ad u v) (ad u (sm (-𝟙) v)) t = ad u (sm t v) := by
  let w := ad u (sm t v)
  have eq : sm (inv two) (sm two w) = w :=
    pair_eq (inv_cancel (mulI two_ne) _) (inv_cancel (mulI two_ne) _)
  refine Eq.trans ?_ eq
  unfold pointOn w
  apply congrArg (sm (inv two))
  exact pair_eq (by xring [sm,ad,two]) (by xring [sm,ad,two])

theorem edge_axis (t : F) : pointOn pe (-𝟙,𝟘) t = (t,𝟘) := by
  have a : ad po (pe : Pt F) = pe := pair_eq (by xring [po,pe,ad]) (by xring [po,pe,ad])
  have b : ad po (sm (-𝟙) (pe : Pt F)) = (-𝟙,𝟘) :=
    pair_eq (by xring [po,pe,ad,sm]) (by xring [po,pe,ad,sm])
  have eq := edge_affine po pe t
  rw [a,b] at eq
  exact eq.trans (pair_eq (by xring [po,pe,ad,sm]) (by xring [po,pe,ad,sm]))

/-- What is fixed on an arbitrary edge, including the non-incident case. -/
theorem edge_eval (pos : Design.Positive A) (law : Design.AverageLaw compactPoint A)
    (ret : slice A (fun z => across z*(across z)†) = 𝟘)
    (x y : Pt F) (f : Pt F → F) :
    slice A (fun z => f (pointOn x y (z*z))) = two * (f x + f y) := by
  obtain ⟨i,sq,_,_,all⟩ := (pencil_rule pos law).mp ret
  rw [all,mul1,show (-𝟙 : F)* -𝟙 = 𝟙 by xring,show -i * -i = i*i by xring,sq,
    (edge_ends x y).1,(edge_ends x y).2]
  xring [two]

#print axioms pointOn
#print axioms edge_ends
#print axioms edge_affine
#print axioms edge_axis
#print axioms edge_eval
end Concise.FieldModel.AngularRead
