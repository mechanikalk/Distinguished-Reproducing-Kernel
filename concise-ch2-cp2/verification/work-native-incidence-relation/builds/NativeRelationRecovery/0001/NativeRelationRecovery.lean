import NativeRelationDimension
import NativeRelationIsometry

/-! Repetition of relational pullback alone gives the isometry and
determines the entire entering relation. Rescaling recovers a unique
overlap from its incidences before either signed profile is evaluated. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1700000
namespace Concise.NativeRelationSelection
open NativeSelection NativeCompletedScalarAlgebra
open NativeReturnObservations (joint_by_readings)
variable {m : Nat} {u v : Vec m} {P : Relation m}

theorem isometry (h : Stable u v P) (x y : Vec m) :
    overlap (generator u v x) (generator u v y)=overlap x y := by
  apply isometry_of_zeros
  intro a b
  exact ((h.1.1 (generator u v a) (generator u v b)).symm.trans (h.2 a b)).trans (h.1.1 a b)

theorem joint (h : Stable u v P) : Joint u v :=
  (joint_by_readings u v).mp ⟨admits_of_isometry u v (isometry h) true,readings h.1⟩

theorem entering (h : Stable u v P) : P=orthogonal := by
  have inv := NativeReturnObservations.inverse (joint h)
  have he (a b : Vec m) :
      P (generator u v a) (generator u v b) ↔ orthogonal (generator u v a) (generator u v b) := by
    have ht := h.1.1 a b
    unfold orthogonal at ht ⊢
    rw [isometry h]
    exact ht
  funext x y
  have hh := he (smul (-1) (generator u v x)) (smul (-1) (generator u v y))
  rw [(inv x).1,(inv y).1] at hh
  exact propext hh

theorem stable_iff (u v : Vec m) (P : Relation m) : Stable u v P ↔ Joint u v ∧ P=orthogonal := by
  constructor
  · exact fun h => ⟨joint h,entering h⟩
  · rintro ⟨hj,rfl⟩
    have hd := dimension_of_selected (hj true)
    subst m
    have hi := global_isometry ((admits_iff _ _ _).mp (hj true).2.2).2
    have hp (x y : Vec 2) : returned u v orthogonal x y ↔ orthogonal x y := by
      unfold returned orthogonal
      rw [hi]
    exact ⟨⟨hp,(hp _ _).mpr ((orthogonal_line u v).mpr ((joint_by_readings _ _).mpr hj).2)⟩,
      fun x y => hp (generator u v x) (generator u v y)⟩

def Decodes (P : Relation m) (g : Vec m → Vec m → Scalar) : Prop :=
  ∀ x y t, P (smul t x) y ↔ 1+t*g x y=0

theorem decodes (h : Stable u v P) (g : Vec m → Vec m → Scalar) :
    Decodes P g ↔ g=overlap := by
  rw [entering h]
  constructor
  · intro hg
    funext x y
    apply affine_zeros_determine
    intro t
    have he := hg x y t
    unfold orthogonal at he
    rw [overlap_smul_left] at he
    exact he.symm
  · rintro rfl x y t
    unfold orthogonal
    rw [overlap_smul_left]

/-- Even before stationarity the returned relation determines the overlap. -/
theorem first_decode (h : First u v P) (g : Vec m → Vec m → Scalar) :
    Decodes (returned u v P) g ↔ g=overlap := by
  have hd : returned u v P=orthogonal := funext fun x => funext fun y => propext (h.1 x y)
  rw [hd]
  constructor
  · intro hg
    funext x y
    apply affine_zeros_determine
    intro t
    have he := hg x y t
    unfold orthogonal at he
    rw [overlap_smul_left] at he
    exact he.symm
  · rintro rfl x y t
    unfold orthogonal
    rw [overlap_smul_left]

def Renders (P : Relation m) (k : Bool → Vec m → Vec m → Scalar) : Prop :=
  ∃ g, Decodes P g ∧ ∀ sign x y, k sign x y=profile sign (m+1) (g x y)

theorem renders_iff (h : Stable u v P) (k : Bool → Vec m → Vec m → Scalar) :
    Renders P k ↔ k=fun sign => kernel sign := by
  constructor
  · rintro ⟨g,hg,hk⟩
    rw [(decodes h _).mp hg] at hk
    exact funext fun sign => funext fun x => funext fun y => hk sign x y
  · rintro rfl
    exact ⟨_,(decodes h _).mpr rfl,fun _ _ _ => rfl⟩

theorem stable_test (u v : Vec m) (P : Relation m) :
    Stable u v P ↔ P=orthogonal ∧ NativeIncidence.Fixed u v (canonical true m) := by
  rw [stable_iff,NativeIncidence.fixed_characterization]
  exact ⟨fun h => ⟨h.2,h.1,rfl⟩,fun h => ⟨h.2.1,h.1⟩⟩

end Concise.NativeRelationSelection
