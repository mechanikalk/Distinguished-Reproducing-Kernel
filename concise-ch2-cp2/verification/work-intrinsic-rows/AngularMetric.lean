import AngularSpread

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.AngularRead
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast ClaudeModel.SixPhase
variable {F : Type} [Fld F] {S : F → Prop} {L : (F → F) → F} {a b c d x y z : F}

open NativeIncidenceDiagram.LocalBook
open NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

/-- Evaluate the factor recovered by translation on the original incidence plane. -/
theorem axial_factor (a b : F) :
    NearForm Q pe pf po (a,𝟘) (b,𝟘) (𝟙+a*b†,𝟘) := by
  have p := (model_tests F).1.geometry.spine
  refine (near_form p _ _ _).mpr ⟨_,line_pair p (model_axis a) (model_adjoint b)
    (model_times a b†),?_⟩
  exact (p.incidence.projective_plus p.moves _ _ _).mpr (model_plus 𝟙 (a*b†))

theorem axial_readings (ux : x*x† = 𝟙) (uy : y*y† = 𝟙) {v : F}
    (norm : (𝟙+x*y†)*(𝟙+y*x†) = v*four) :
    (∀ r, RowSpread Q pe pf po (x,𝟘) (y,𝟘) r ↔ r = (v,𝟘)) ∧
    (∀ r, RowQuadrance Q pe pf po (x,𝟘) (y,𝟘) r ↔ r = (𝟙 + -v,𝟘)) := by
  have p := (model_tests F).1.geometry.spine
  have anc := (model_tests F).1.geometry.anchor
  have mul (a b : F) : CentreMul Q pe pf po (a,𝟘) (b,𝟘) (a*b,𝟘) :=
    (centre_mul p _ _ _).mpr ((p.incidence.projective_times p.moves _ _ _).mpr (model_times a b))
  have diag (t : F) (ut : t*t† = 𝟙) : NearForm Q pe pf po (t,𝟘) (t,𝟘) (two,𝟘) := by
    have e := axial_factor t t
    rw [ut] at e
    exact e
  have cross := mul (𝟙+x*y†) (𝟙+y*x†)
  rw [norm] at cross
  have den : ¬ NativeIncidencePlane.Origin Q ((four : F),𝟘) :=
    fun e => (mul_ne two_ne two_ne) (congrArg Prod.fst (origin_iff'.mp e))
  have add : ShiftAdd Q pe pf po (v,𝟘) (𝟙 + -v,𝟘) pe := by
    refine (shift_add p _ _ _).mpr ((p.incidence.projective_plus p.moves _ _ _).mpr ?_)
    exact (model_plus_iff v (𝟙 + -v) _).mpr (pair_eq (by xring) rfl)
  have val : ReadGram Q pe pf po (NearForm Q pe pf po) (x,𝟘) (y,𝟘)
      (𝟙 + -v,𝟘) (v,𝟘) :=
    ⟨_,_,_,_,_,_,diag x ux,diag y uy,axial_factor x y,axial_factor y x,
      mul two two,den,cross,mul v four,add⟩
  have convert (q t : Pt F) := (row_measure p anc (x,𝟘) (y,𝟘) q t).trans
    (read_gram p anc (near_form p) _ _ _ _)
  have m := (read_gram p anc (near_form p) _ _ _ _).mp val
  obtain ⟨q,t,_,qeq,teq⟩ := (signed_domains p anc (x,𝟘) (y,𝟘)).1
  have eqt := (teq _).mp ⟨_,m⟩
  have eqq := (qeq _).mp ⟨_,m⟩
  constructor
  · intro r
    exact (exists_congr fun a => convert a r).trans
      ((teq r).trans ⟨fun e => e.trans eqt.symm,fun e => e.trans eqt⟩)
  intro r
  exact (exists_congr fun b => convert r b).trans
    ((qeq r).trans ⟨fun e => e.trans eqq.symm,fun e => e.trans eqq⟩)

theorem axial_projective (ux : x*x† = 𝟙) (uy : y*y† = 𝟙) :
    let v := projectionSquare x y * inv four
    (∀ r, RowSpread Q pe pf po (x*x,𝟘) (y*y,𝟘) r ↔ r = (v,𝟘)) ∧
    (∀ r, RowQuadrance Q pe pf po (x*x,𝟘) (y*y,𝟘) r ↔ r = (𝟙 + -v,𝟘)) := by
  have square {z : F} (e : z*z† = 𝟙) : (z*z)*(z*z)† = 𝟙 := by
    refine Eq.trans (b:=(z*z†)*(z*z†)) ?_ ?_
    · xring
    rw [e,mul1]
  refine axial_readings (square ux) (square uy) ?_
  rw [mulA (projectionSquare x y),mulC (inv _),mulI (a:=four) (mul_ne two_ne two_ne),mul1,projection_axis ux uy]
  xring

/-- Scaling by the diagonal denominator identifies the recovered spread
    without making any choice of values outside S. -/
theorem spread_graph (ux : x*x† = 𝟙) (uy : y*y† = 𝟙) (v : F) :
    RowSpread Q pe pf po (x*x,𝟘) (y*y,𝟘) (v,𝟘) ↔
      projectionSquare x y = four*v := by
  refine ((axial_projective ux uy).1 _).trans ?_
  have ki : (four : F)*inv four = 𝟙 := mulI (mul_ne two_ne two_ne)
  constructor
  · intro e
    have f : v = projectionSquare x y * inv four := congrArg Prod.fst e
    rw [f,mul_left_comm,ki,mul1]
  intro e
  rw [e,mulC four v,mulA,ki,mul1]

#print axioms axial_factor
#print axioms axial_readings
#print axioms axial_projective
#print axioms spread_graph
end Concise.FieldModel.AngularRead
