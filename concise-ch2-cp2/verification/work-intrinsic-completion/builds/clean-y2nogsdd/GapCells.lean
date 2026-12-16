import CentreEntry

/-! On the field plane the incidence grid has its expected coordinates.
The diagonal probe reads addition, and the ray through (1,b) reads
multiplication. These computations also identify every possible output. -/
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.FieldModel
open ClaudeModel ClaudeModel.Fld
open NativeIncidencePlane (Radial Same Grid Corner Plus Times)
open NativeIncidenceDiagram.LocalBook.Profile.Seed (moves)
variable {F : Type} [Fld F]

theorem model_axis (a : F) : Radial Q pe (a, 𝟘) := by
  have eq : sm a pe = (a, 𝟘) := pair_eq (mul1 a) (mul_zero a)
  exact eq ▸ radial_sm a pe

theorem model_axis_iff (x : Pt F) : Radial Q pe x ↔ ∃ a, x=(a, 𝟘) := by
  constructor
  · intro rx
    obtain ⟨a,eq⟩ := dep pe_ne (radial_det rx)
    exact ⟨a,eq.trans (pair_eq (mul1 a) (mul_zero a))⟩
  rintro ⟨a,rfl⟩
  exact model_axis a

theorem model_corner : Corner (Q : Pt F → Pt F → Prop) pe pf (𝟙, 𝟙) := by
  refine ⟨(same_iff' pe_ne).mpr ?_,(same_iff' pf_ne).mpr ?_⟩
  · rw [h_pe,h_pe]
    rfl
  · rw [h_pf,h_pf]
    rfl

theorem model_grid (a b : F) : Grid Q pe pf (a, 𝟘) (b, 𝟘) (a,b) := by
  have eq : sm b (𝟙, 𝟙) = (b,b) := pair_eq (mul1 b) (mul1 b)
  have diagonal : Radial Q (𝟙, 𝟙) (b,b) := eq ▸ radial_sm b (𝟙, 𝟙)
  refine ⟨model_axis a,model_axis b,(same_iff' pe_ne).mpr ?_,_,_,model_corner,diagonal,
    (same_iff' pe_ne).mpr ?_,(same_iff' pf_ne).mpr ?_⟩
  · rw [h_pe,h_pe]
  · rw [h_pe,h_pe]
  · rw [h_pf,h_pf]

theorem model_plus (a b : F) : Plus Q pe pf (a, 𝟘) (b, 𝟘) (a+b, 𝟘) := by
  have nz : ((𝟙, 𝟙) : Pt F) ≠ po := fun eq => Fld.one_ne_zero (congrArg Prod.fst eq)
  refine ⟨model_axis _,_,_,model_grid a b,model_corner,(same_iff' nz).mpr ?_⟩
  fring [h]

theorem model_times (a b : F) : Times Q pe pf (a, 𝟘) (b, 𝟘) (a*b, 𝟘) := by
  have eq : sm a (𝟙,b) = (a,a*b) := pair_eq (mul1 a) rfl
  exact ⟨_,_,model_grid a (a*b),model_grid 𝟙 b,eq ▸ radial_sm a (𝟙,b)⟩

theorem model_plus_iff (a b : F) (z : Pt F) :
    Plus Q pe pf (a, 𝟘) (b, 𝟘) z ↔ z=(a+b, 𝟘) := by
  have p := (model_tests F).1.geometry.spine
  exact ⟨fun g => (moves p.incidence p.moves).single p.origin g (model_plus a b),
    fun eq => eq.symm ▸ model_plus a b⟩

theorem model_times_iff (a b : F) (z : Pt F) :
    Times Q pe pf (a, 𝟘) (b, 𝟘) z ↔ z=(a*b, 𝟘) := by
  have p := (model_tests F).1.geometry.spine
  exact ⟨fun g => p.incidence.rays.single g (model_times a b),
    fun eq => eq.symm ▸ model_times a b⟩

#print axioms model_axis
#print axioms model_axis_iff
#print axioms model_corner
#print axioms model_grid
#print axioms model_plus
#print axioms model_times
#print axioms model_plus_iff
#print axioms model_times_iff
end Concise.FieldModel
