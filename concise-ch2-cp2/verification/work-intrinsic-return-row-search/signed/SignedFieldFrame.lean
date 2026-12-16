import SignedCrossRoots
import ClaudeStart
import GapCells

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]
variable {x y k : Pt F} {H G : Pt F → Pt F → Prop}

/-- On the compact field plane each row has just one name. -/
theorem hs_model_radial (al : Aligned ClaudeModel.Q k x) : Radial ClaudeModel.Q k x := by
  obtain ⟨t,kt,tx⟩ := al
  exact row_inj tx ▸ kt

/-- The inverse of the model's perpendicular map sends pf to pe.
    It is available even for the identity involution. -/
theorem hs_model_perpendicular (F : Type) [Fld F] :
    ∃ R, hs_perp_motion (ClaudeModel.Q : Pt F → Pt F → Prop) R ∧ R pf pe ∧
      R (perp pf) pf := by
  let R := fun x u : Pt F => x = perp u
  have fe : R pf pe := pair_eq (by fring [pf,perp,pe]) (by fring [pf,perp,pe])
  refine ⟨R,⟨⟨?_,fun y => ⟨perp y,rfl⟩,?_⟩,?_⟩,fe,rfl⟩
  · intro x
    exact ⟨(x.2†,-(x.1†)),pair_eq (by fring [perp]) (by fring [perp])⟩
  · intro x y u v xu yv
    change x = perp u at xu
    change y = perp v at yv
    cases xu
    cases yv
    have eq : h (perp u) (perp v) = h v u := by fring [h,perp]
    exact ⟨fun q => Q_symm (show ClaudeModel.Q v u from eq.symm.trans q),
      fun q => eq.trans (Q_symm q)⟩
  intro x u xu y yx hit
  change x = perp u at xu
  cases xu
  have dy := radial_det (hs_model_radial (total_aligned_flip yx))
  have val : h y u = -(det (perp u) y) := by fring [h,det,perp]
  have zero : h y u = 𝟘 := val.trans ((congrArg Neg.neg dy).trans Fld.neg_zero)
  exact neg_one_ne_zero ((show h y u = -𝟙 from hit).symm.trans zero)

theorem hs_model_cover (x : Pt F) :
    (∃ t, Radial ClaudeModel.Q pf t ∧ ClaudeModel.Q x t) ∨ Aligned ClaudeModel.Q pe x := by
  rcases Fld.dec x.2 𝟘 with zero|live
  · exact .inr (rw_align ((FieldModel.model_axis_iff x).mpr ⟨x.1,pair_eq rfl zero⟩))
  have nz : h x pf ≠ 𝟘 := fun eq => live ((h_pf x).symm.trans eq)
  obtain ⟨j,hj⟩ : ∃ j, h x pf * j = 𝟙 := ⟨_,mulI nz⟩
  have eval : h x (sm ((-j)†) pf) = -(h x pf * j) :=
    (h_sm_right _ _ _).trans (by fring)
  exact .inl ⟨_,ClaudeModel.radial_sm _ pf,eval.trans (congrArg Neg.neg hj)⟩

/-- Every model field gives all the frame clauses except the separately
    stated closure test. Neither choice of involution is presumed here. -/
theorem hs_model_base (F : Type) [Fld F] :
    ∃ R N, hs_frame_base (ClaudeModel.Q : Pt F → Pt F → Prop) pe po pf R N := by
  obtain ⟨R,rot,fe,zf⟩ := hs_model_perpendicular F
  obtain ⟨N,slide,oe⟩ := model_slide (F := F)
  obtain ⟨n,no⟩ := slide.toParallel.onto po
  have sym : ∀ x y : Pt F, ClaudeModel.Q x y → ClaudeModel.Q y x := fun _ _ => Q_symm
  have zero : Origin ClaudeModel.Q (po : Pt F) := not_Q_po
  have zn := hs_slide_preimage sym rot fe zero slide oe no zf
  have ze : ClaudeModel.Q (perp (pf : Pt F)) pe := (h_pe _).trans (by fring [perp,pf])
  refine ⟨R,N,sym,zero,.inr ⟨n,no,(zn pe).mp ze⟩,rot,fe,slide,oe,hs_model_cover,?_⟩
  intro x _
  obtain ⟨V,a,g,xa,ra,_⟩ := model_orbits x
  exact ⟨a,V,g,xa,rw_align ra⟩

/-- An arbitrary paired action on this model is forced to be a scalar
    action. This uses parallel comparison and the blank row alone. -/
theorem hs_model_scalar (p : sc_pair ClaudeModel.Q H G) :
    ∃ c : F, ∀ x y, H x y → y = sm c x := by
  have sym : ∀ x y : Pt F, ClaudeModel.Q x y → ClaudeModel.Q y x := fun _ _ => Q_symm
  have zero : Origin ClaudeModel.Q (po : Pt F) := not_Q_po
  have ne : ¬ Origin ClaudeModel.Q (pe : Pt F) := not_origin.mpr pe_ne
  have s := sx_graph sym zero ne
  have m := parallel_under s.reverse (sc_link sym s p).parallel
  obtain ⟨u,ou⟩ := p.1.1 po
  have eq : u = po := origin_iff'.mp ((sc_origin p ou).mp zero)
  exact par_scal m (show H po po from eq ▸ ou)

#print axioms hs_model_radial
#print axioms hs_model_perpendicular
#print axioms hs_model_cover
#print axioms hs_model_base
#print axioms hs_model_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
