import RHReadingSplit
import RHReadingRaw

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)
open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {H G : Pt F → Pt F → Prop}

theorem back (x : Pt F) : reflection (reflection x) = x :=
  pair_eq (by fring [reflection]) (by fring [reflection])

theorem reflected : Bridge ClaudeModel.Q ClaudeModel.Q (fun x y : Pt F => y = reflection x) := by
  refine ⟨fun _ => ⟨_,rfl⟩,fun y => ⟨reflection y,(back y).symm⟩,?_⟩
  intro x y u v xu yv
  cases xu
  cases yv
  exact uncolumn.symm.trans row

theorem directions (k x : Pt F) : Aligned ClaudeModel.Q k x ↔ Aligned bilinear k x :=
  ⟨fun a => aligned.mpr (hs_model_radial a),fun a => rw_align (aligned.mp a)⟩

theorem reflected_directions (k x : Pt F) :
    Aligned ClaudeModel.Q k x ↔ Aligned bilinear (reflection k) (reflection x) :=
  (ir_aligned reflected (show reflection k = reflection k from rfl)
    (show reflection x = reflection x from rfl)).trans (directions _ _)

/-- Undo the column permutation on the second action. The first action
    now belongs to a paired motion on the original Hermitian plane. -/
theorem untwist (p : sc_pair bilinear H G) :
    sc_pair ClaudeModel.Q H (fun x y => G (reflection x) (reflection y)) := by
  refine ⟨⟨p.1.1,p.1.2.1,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro x y xy k
    exact (directions k x).trans ((p.1.2.2 xy k).trans (directions k y).symm)
  · intro x
    obtain ⟨y,xy⟩ := p.2.1.1 (reflection x)
    refine ⟨reflection y,?_⟩
    change G (reflection x) (reflection (reflection y))
    rw [back]
    exact xy
  · intro y
    obtain ⟨x,xy⟩ := p.2.1.2.1 (reflection y)
    refine ⟨reflection x,?_⟩
    change G (reflection (reflection x)) (reflection y)
    rw [back]
    exact xy
  · intro x y xy k
    exact (reflected_directions k x).trans
      ((p.2.1.2.2 xy (reflection k)).trans (reflected_directions k y).symm)
  intro x y u v xu yv
  exact uncolumn.symm.trans ((p.2.2 xu yv).trans uncolumn)

/-- The raw reading is defined everywhere, even on isotropic lines.
    One representative is the bilinear pairing on the first axis. -/
theorem value (x y : Pt F) :
    RawRead bilinear pe x y (x.1 * y.1 + x.2 * y.2,𝟘) := by
  refine ⟨frame_direction.mpr (aligned.mpr ((FieldModel.model_axis_iff _).mpr ⟨_,rfl⟩)),?_,?_⟩
  · intro A B p i j xi ej
    obtain ⟨c,act⟩ := hs_model_scalar (untwist (repeat_paired.mp p))
    have eq : i.1 * y.1 + i.2 * y.2 = j.1 * (x.1 * y.1 + x.2 * y.2) + j.2 * 𝟘 := by
      rw [act x i xi,act pe j ej]
      fring [sm,pe]
    exact ⟨fun hit => eq.symm.trans hit,fun hit => eq.trans hit⟩
  rcases Fld.dec (x.1 * y.1 + x.2 * y.2) 𝟘 with z|nz
  · exact .inl (origin.mpr (pair_eq z rfl))
  let c := Fld.inv (x.1 * y.1 + x.2 * y.2)
  have cn : c ≠ 𝟘 := by
    intro eq
    exact Fld.one_ne_zero ((mulI nz).symm.trans
      ((congrArg (fun a => (x.1 * y.1 + x.2 * y.2) * a) eq).trans (Fld.mul_zero _)))
  refine .inr ⟨_,_,sm c x,repeat_paired.mpr (pair cn),rfl,?_⟩
  have eq : (sm c x).1 * y.1 + (sm c x).2 * y.2 = (x.1 * y.1 + x.2 * y.2) * c :=
    by fring [sm]
  exact eq.trans (mulI nz)

theorem total (x y : Pt F) : ∃ a, RawRead bilinear pe x y a :=
  ⟨_,value x y⟩

#print axioms back
#print axioms reflected
#print axioms directions
#print axioms reflected_directions
#print axioms untwist
#print axioms value
#print axioms total
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Split
