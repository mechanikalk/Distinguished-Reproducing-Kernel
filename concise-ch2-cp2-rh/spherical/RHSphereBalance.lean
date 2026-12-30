import RHSphereCell

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- The two coordinate equations imply (p+a)+3v=k+q. -/
theorem sphere_balance (w : rw_marked Q e o f M D P)
    (cell : BranchCell Q e o p q r s u v a k)
    (pa : IntrinsicSum Q p a i) (kq : IntrinsicSum Q k q j)
    (vv : IntrinsicSum Q v v x) (xv : IntrinsicSum Q x v y) :
    IntrinsicSum Q i y j := by
  obtain ⟨_,_,_,_,ru,sv,rv,d,uv,da⟩ := cell
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨b,av⟩ := add a v
  obtain ⟨c,rs⟩ := add r s
  have ub := az_rotate w uv (an_swap w av) da
  have pb := defect_assoc w ru ub rs
  have iv := defect_assoc w pa av pb
  have cx := raq_medial w rv sv rs vv kq
  exact az_rotate w iv (an_swap w xv) cx

/-- Multiplicity one for every pair of labels, up to comparison rows.
    No injectivity principle for the names of points is required. -/
theorem sphere_injective (w : rw_marked Q e o f M D P)
    (first : BranchCell Q e o p q r s u v a k)
    (other : BranchCell Q e o p q A B C E b l)
    (ab : SameRow Q a b) (kl : SameRow Q k l) :
    SameRow Q r A ∧ SameRow Q s B ∧ SameRow Q u C ∧ SameRow Q v E := by
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  obtain ⟨i,pa⟩ := add p a
  obtain ⟨j,kq⟩ := add k q
  obtain ⟨x,vv⟩ := add v v
  obtain ⟨y,xv⟩ := add x v
  obtain ⟨z,gg⟩ := add E E
  obtain ⟨t,zg⟩ := add z E
  have iy := sphere_balance w first pa kq vv xv
  have it := sphere_balance w other ((ag_rows w am_refl ab am_refl).mp pa)
    ((ag_rows w kl am_refl am_refl).mp kq) gg zg
  obtain ⟨m,ee⟩ := add e e
  obtain ⟨n,me⟩ := add m e
  have ve := (am_cancel w (three_positive w ee me).2 (band_triple w ee me vv xv)
    (band_triple w ee me gg zg)).mpr (g.cancel iy it am_refl)
  obtain ⟨_,_,_,_,ru,sv,rv,_⟩ := first
  obtain ⟨_,_,_,_,ac,be,ae,_⟩ := other
  have ra := g.cancel (an_swap w ((ag_rows w am_refl ve am_refl).mp rv)) (an_swap w ae) kl
  have sb := g.cancel (an_swap w ((ag_rows w am_refl ve am_refl).mp sv)) (an_swap w be) am_refl
  exact ⟨ra,sb,g.cancel ((ag_rows w ra am_refl am_refl).mp ru) ac am_refl,ve⟩

#print axioms sphere_balance
#print axioms sphere_injective
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
