import SignedFieldFrame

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

theorem hs_model_line (c : F) (al : Aligned ClaudeModel.Q k x) :
    Aligned ClaudeModel.Q k (sm c x) := by
  rcases decP k po with blank|live
  · cases blank
    exact rw_align (.inr (fun ⟨t,pt,_⟩ => not_Q_po t pt))
  obtain ⟨d,dx⟩ := dep live (radial_det (hs_model_radial al))
  cases dx
  have eq : sm (c*d) k = sm c (sm d k) := pair_eq (mulA _ _ _) (mulA _ _ _)
  exact eq ▸ rw_align (ClaudeModel.radial_sm (c*d) k)

theorem hs_model_motion {c : F} (nz : c ≠ 𝟘) :
    LineMotion ClaudeModel.Q (fun x y : Pt F => y = sm c x) := by
  have p := scale_parallel nz
  refine ⟨p.total,p.onto,?_⟩
  intro x y xy k
  cases xy
  refine ⟨hs_model_line c,?_⟩
  intro al
  have eq : sm (Fld.inv c) (sm c x) = x :=
    pair_eq (inv_cancel (mulI nz) x.1) (inv_cancel (mulI nz) x.2)
  exact eq ▸ hs_model_line (Fld.inv c) al

/-- Both legs are determined by one nonzero multiplier. -/
theorem hs_model_scale_pair {c : F} (nz : c ≠ 𝟘) :
    sc_pair ClaudeModel.Q (fun x y : Pt F => y = sm c x)
      (fun x y : Pt F => y = sm (Fld.inv c)† x) := by
  have live : Fld.inv c ≠ 𝟘 := by
    intro z
    have eq := congrArg (fun b => c * b) z
    exact Fld.one_ne_zero ((mulI nz).symm.trans (eq.trans (Fld.mul_zero c)))
  refine ⟨hs_model_motion nz,hs_model_motion (cj_ne live),?_⟩
  intro x y u v xu yv
  cases xu
  cases yv
  have read : h (sm c x) (sm (Fld.inv c)† y) = h x y := by
    have step : (Fld.inv c)†† * h (sm c x) y = Fld.inv c * (c * h x y) :=
      (congrArg (fun m => m * h (sm c x) y) (cjJ (Fld.inv c))).trans
        (congrArg (fun m => Fld.inv c * m) (h_sm_left c x y))
    exact (h_sm_right _ _ _).trans (step.trans (inv_cancel (mulI nz) _))
  exact ⟨fun hit => read.trans hit,fun hit => read.symm.trans hit⟩

/-- A nonzero vector detects a multiplier by one inner product. -/
theorem hs_model_injective {a b : F} (nx : x ≠ po) (eq : sm a x = sm b x) : a = b := by
  have step : a * h x x = b * h x x :=
    (h_sm_left a x x).symm.trans ((congrArg (fun t => h t x) eq).trans (h_sm_left b x x))
  exact ClaudeModel.mul_cancel (ClaudeModel.norm_ne nx)
    ((mulC _ _).trans (step.trans (mulC _ _)))

/-- Detect a square at any nonzero mark, without identifying its
    coordinates or choosing a basis through it. -/
theorem hs_model_squares_at (nx : ¬ Origin ClaudeModel.Q x)
    (roots : ∀ y, Aligned ClaudeModel.Q x y → Origin ClaudeModel.Q y ∨
      ∃ H G i, sc_pair ClaudeModel.Q H G ∧ H x i ∧ H i y) :
    ∀ a : F, ∃ b : F, b*b = a := by
  intro a
  have live := not_origin.mp nx
  rcases roots _ (rw_align (ClaudeModel.radial_sm a x)) with blank|⟨H,G,i,p,xi,ia⟩
  · have zero : sm ((𝟘 : F)*𝟘) x = po := pair_eq (by fring [sm,po]) (by fring [sm,po])
    exact ⟨𝟘,hs_model_injective live (zero.trans (origin_iff'.mp blank).symm)⟩
  obtain ⟨c,m⟩ := hs_model_scalar p
  have eq : sm (c*c) x = sm c (sm c x) := pair_eq (mulA _ _ _) (mulA _ _ _)
  exact ⟨c,hs_model_injective live
    (eq.trans ((congrArg (sm c) (m _ _ xi)).symm.trans (m _ _ ia).symm))⟩

/-- On the comparison models, crossing closure is exactly
    surjectivity of the square map, including zero. -/
theorem hs_model_closure (F : Type) [Fld F] :
    hs_axis_closure (ClaudeModel.Q : Pt F → Pt F → Prop) pe ↔
      ∀ a : F, ∃ b : F, b*b = a := by
  obtain ⟨R,N,sym,zero,_,rot,fe,slide,oe,_,_⟩ := hs_model_base F
  have ne : ¬ Origin ClaudeModel.Q (pe : Pt F) := not_origin.mpr pe_ne
  have nf : ¬ Origin ClaudeModel.Q (pf : Pt F) := not_origin.mpr pf_ne
  have off := ge_off sym nf (fun t et => hs_perp_line rot fe (rw_align et))
  constructor
  · intro closed
    exact hs_model_squares_at ne (hs_closure_roots sym rot fe zero slide oe off ne closed)
  intro squares
  apply hs_roots_close sym
  intro x ex
  obtain ⟨a,xa⟩ := (FieldModel.model_axis_iff x).mp (hs_model_radial ex)
  cases xa
  obtain ⟨b,sq⟩ := squares a
  cases sq
  rcases Fld.dec b 𝟘 with z|nz
  · cases z
    exact .inl (origin_iff'.mpr (pair_eq (by fring [po]) rfl))
  exact .inr ⟨_,_,sm b pe,hs_model_scale_pair nz,rfl,
    pair_eq (by fring [sm,pe]) (by fring [sm,pe])⟩

#print axioms hs_model_line
#print axioms hs_model_motion
#print axioms hs_model_scale_pair
#print axioms hs_model_injective
#print axioms hs_model_squares_at
#print axioms hs_model_closure
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
