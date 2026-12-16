import ReturnNextProbes


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- Inverting a represented cube gives another represented cube,
    including the zero convention on the projective pole. -/
theorem nx_invert (p : Spine Q e f o) (ab : Abelian Q e f)
    (cube : Cube Q e a x) :
    ∃ b y, Radial Q e b ∧ Cube Q e b y ∧
      ((Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y) := by
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,_,last⟩ := id cube
  have ba := (mul _ _ _).mp last
  have ra := (product_axes ba).2
  rcases p.split ra with zero|live
  · have zx := (compact_cube_zero p cube).mpr zero
    exact ⟨a,x,ra,cube,.inl ⟨zx,zx⟩⟩
  obtain ⟨b,rb,_,inv,_⟩ := p.two_sided_inverse ra live
  obtain ⟨c,bb⟩ := p.product rb rb
  obtain ⟨y,cb⟩ := p.product (product_axis bb) rb
  have cy : Cube Q e b y := ⟨c,(mul _ _ _).mpr bb,(mul _ _ _).mpr cb⟩
  have ee := (mul _ _ _).mpr (p.unit_left (x:=e) (.inl rfl))
  have ce : Cube Q e e e := ⟨e,ee,ee⟩
  exact ⟨b,y,rb,cy,.inr ((mul _ _ _).mpr (cube_product p ab inv cube cy ce))⟩

theorem nx_swap_inverse (p : Spine Q e f o) (ab : Abelian Q e f)
    (inv : (Origin Q x ∧ Origin Q y) ∨ Projective.inverse Q e x y) :
    (Origin Q y ∧ Origin Q x) ∨ Projective.inverse Q e y x := by
  have mul := p.incidence.projective_times p.moves
  exact inv.imp And.symm (fun h => (mul _ _ _).mpr (ab ((mul _ _ _).mp h)))

/-- Reversal on the reciprocal table has the same scalar adjoint.
    No restriction to points inside the ball is used. -/
theorem nx_reverse (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (xy : Dual Q e false x y u) (yx : Dual Q e false y x v) : Adjoint Q e f u v := by
  obtain ⟨_,ru,_,only⟩ := dual_value p anc ab false x y
  obtain ⟨w,uw⟩ := adjoint_exists p (show Radial Q e u from (only _ xy).symm ▸ ru)
  obtain ⟨a,fa,read⟩ := xy
  change ∃ d, Cube Q e a d ∧ ((Origin Q d ∧ Origin Q u) ∨ Projective.inverse Q e d u) at read
  obtain ⟨d,cube,inv⟩ := read
  obtain ⟨b,_,fb,_⟩ := form_value p false y x
  have mul := p.incidence.projective_times p.moves
  obtain ⟨_,_,last⟩ := id cube
  obtain ⟨t,dt⟩ := adjoint_exists p (product_axis ((mul _ _ _).mp last))
  have image : (Origin Q t ∧ Origin Q w) ∨ Projective.inverse Q e t w := by
    rcases inv with ⟨zd,zu⟩|du
    · obtain rfl := p.pin zd
      obtain rfl := p.pin zu
      exact .inl ⟨(adjoint_unique p (adjoint_zero p) dt) ▸ p.origin,
        (adjoint_unique p (adjoint_zero p) uw) ▸ p.origin⟩
    exact .inr ((mul _ _ _).mpr (ab (dt.inverse p uw ((mul _ _ _).mp du))))
  have back : Dual Q e false y x w :=
    ⟨b,fb,t,adjoint_cube p (form_hermitian p fa fb) cube dt,image⟩
  obtain ⟨_,_,_,get⟩ := dual_value p anc ab false y x
  exact ((get _ back).trans (get _ yx).symm) ▸ uw

#print axioms nx_invert
#print axioms nx_swap_inverse
#print axioms nx_reverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
