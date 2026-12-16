import ModCellBase

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
namespace RootCell
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.FieldModel.PhaseGrowth (SymmetricReturn)
open Probes (Entries)

variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w k : X}

/-- For nonzero w the two shifted norms w+1 and 1+w⁻¹ have ratio w. -/
theorem roots_of_shift (p : Spine Q e f o) (ab : Abelian Q e f)
    (shift : ∀ w a, SquareValue Q e f w → Plus Q e f e w a →
      ∃ b, Adjoint Q e f b b ∧ Times Q e f b b a) : FixedRoots Q e f := by
  intro w sw
  have op := Seed.moves p.incidence p.moves
  have rw' := (norm_square_fixed p sw).1
  rcases axis_split p rw' (zero_axis p.origin) with eq|ne
  · subst w
    exact ⟨o,adjoint_zero p,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨r,rr,_,wr,_⟩ := p.two_sided_inverse rw' (fun h => ne (p.pin h))
  have sr := square_inverse p (unit_central ab) sw wr
  obtain ⟨k,ek⟩ := op.sum_exists p.origin (a:=e) (.inl rfl) rr
  obtain ⟨d,wk⟩ := p.product rw' ek.1
  have ed := op.commute p.origin (p.left_dist ek (p.unit_right rw') wr wk)
  obtain ⟨_,fu,uu⟩ := shift w d sw ed
  obtain ⟨_,fv,vv⟩ := shift r k sr ek
  exact root_ratio p ab wk (norm_sum_live p (unit_square p) sr p.unit ek) fu uu fv vv

/-- A fixed root of a³ divided by a gives a fixed root of a. -/
theorem root_of_cube (p : Spine Q e f o) (ab : Abelian Q e f)
    (fa : Adjoint Q e f a a) (na : ¬ Origin Q a) (ca : Cube Q e a d)
    (ft : Adjoint Q e f t t) (tt : Times Q e f t t d) :
    ∃ b, Adjoint Q e f b b ∧ Times Q e f b b a := by
  obtain ⟨_,sq,cu⟩ := ca
  have mul := p.incidence.projective_times p.moves
  have aa := (mul _ _ _).mp sq
  exact root_ratio p ab (ab ((mul _ _ _).mp cu)) (p.product_nonzero na na aa) ft tt fa aa

theorem cube_fixed (p : Spine Q e f o) (ab : Abelian Q e f)
    (fb : Adjoint Q e f b b) (ct : Cube Q e b t) : Adjoint Q e f t t := by
  obtain ⟨_,sq,cu⟩ := ct
  have mul := p.incidence.projective_times p.moves
  have bb := (mul _ _ _).mp sq
  have cb := (mul _ _ _).mp cu
  exact (fb.product p fb bb bb).product p fb cb (ab cb)

#print axioms roots_of_shift
#print axioms root_of_cube
#print axioms cube_fixed
end RootCell
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
