import NativeIntrinsicOperators

/-! The carrier is defined by observable tests on arbitrary maps.
There is no marked point or chosen unit vector in the specification.
Multiplication is actual composition. The product, sum and adjoint
have to land back among the observable maps. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.NativeIntrinsicOperators
open NativeCompletedPointGeometry (Point)
open NativeCompletedScalarAlgebra
open NativeCompletedCompanionScalars
open NativeJointSigned (Family Specified)
open NativeKernelProjection (Kernels)
open NativeIntrinsicSum (Projects Neutral)
open NativeAxisConstruction (pointSum pointSum_eq)

abbrev Op (I : Type) (k : Kernels) := { F : Map // ScalarMap I k F }

structure Raw (I : Type) (k : Kernels) where
  combine : Point → Point → Point
  base : Op I k
  unit : Op I k
  plus : Op I k → Op I k → Op I k
  minus : Op I k → Op I k
  times : Op I k → Op I k → Op I k
  mirror : Op I k → Op I k
  reciprocal : Op I k → Op I k

variable {I : Type} {k : Kernels} {f : Family I}
structure Tests (A : Raw I k) : Prop where
  empty : Vanishes k A.base.val
  identity : ∀ x, A.unit.val x=x
  neutral : Neutral k A.combine
  projects : Projects I k A.combine
  sum : ∀ F G x, (A.plus F G).val x=A.combine (F.val x) (G.val x)
  opposite : ∀ F, Opposite I F.val (A.minus F).val
  product : ∀ F G x, (A.times F G).val x=F.val (G.val x)
  adjoint : ∀ F, Adjoint k F.val (A.mirror F).val
  preimage : ∀ F, Reciprocal k F.val (A.reciprocal F).val

variable (hf : Specified I f)
include hf in
theorem exists_coefficient (F : Op I f.1) : ∃ a, F.val=scalarAction a :=
  let ⟨a,ha,_⟩ := (map_iff hf _).mp F.property
  ⟨a,ha⟩

def coefficient (F : Op I f.1) := Classical.choose (exists_coefficient hf F)

theorem coefficient_eq (F : Op I f.1) : F.val=scalarAction (coefficient hf F) :=
  Classical.choose_spec (exists_coefficient hf F)

def op (a : Scalar) : Op I f.1 := ⟨scalarAction a,scalar_map hf a⟩

theorem coefficient_op (a : Scalar) : coefficient hf (op hf a)=a :=
  scalarAction_faithful _ _ (fun x => congrFun (coefficient_eq hf (op hf a)).symm x)

theorem op_coefficient (F : Op I f.1) : op hf (coefficient hf F)=F :=
  Subtype.ext (coefficient_eq hf _).symm

def recovered : Raw I f.1 where
  combine := pointSum
  base := op hf 0
  unit := op hf 1
  plus F G := op hf (coefficient hf F + coefficient hf G)
  minus F := op hf (-coefficient hf F)
  times F G := op hf (coefficient hf F * coefficient hf G)
  mirror F := op hf (star (coefficient hf F))
  reciprocal F := op hf (coefficient hf F)⁻¹

theorem recovered_tests : Tests (recovered hf) where
  empty := (vanishes_iff hf _).mpr rfl
  identity := scalarAction_one
  neutral := ((NativeIntrinsicSum.sum_iff f hf _).mpr rfl).1
  projects := ((NativeIntrinsicSum.sum_iff f hf _).mpr rfl).2
  sum := by
    intro F G x
    change scalarAction (_ + _) x=pointSum _ _
    rw [pointSum_eq,scalarAction_add,← coefficient_eq hf F,← coefficient_eq hf G]
  opposite := by
    intro F
    rw [coefficient_eq hf F,opposite_iff]
    rfl
  product := by
    intro F G x
    change scalarAction (_ * _) x=_
    rw [scalarAction_mul,← coefficient_eq hf F,← coefficient_eq hf G]
  adjoint := by
    intro F
    rw [coefficient_eq hf F,adjoint_iff hf]
    rfl
  preimage := by
    intro F
    rw [coefficient_eq hf F,reciprocal_iff hf]
    rfl

theorem tests_iff (A : Raw I f.1) : Tests A ↔ A=recovered hf := by
  constructor
  · intro h
    have hc : A.combine=pointSum := (NativeIntrinsicSum.sum_iff f hf _).mp ⟨h.neutral,h.projects⟩
    have hz : A.base=op hf 0 := Subtype.ext ((vanishes_iff hf _).mp h.empty)
    have hu : A.unit=op hf 1 := Subtype.ext (funext fun x =>
      (h.identity x).trans (scalarAction_one x).symm)
    have ha : A.plus=(recovered hf).plus := by
      funext F G
      apply Subtype.ext
      funext x
      rw [h.sum,hc,(recovered_tests hf).sum]
      rfl
    have hn : A.minus=(recovered hf).minus := by
      funext F
      have hh := h.opposite F
      rw [coefficient_eq hf F,opposite_iff] at hh
      exact Subtype.ext hh
    have hm : A.times=(recovered hf).times := by
      funext F G
      exact Subtype.ext (funext fun x => (h.product F G x).trans
        ((recovered_tests hf).product F G x).symm)
    have hs : A.mirror=(recovered hf).mirror := by
      funext F
      have hh := h.adjoint F
      rw [coefficient_eq hf F,adjoint_iff hf] at hh
      exact Subtype.ext hh
    have hi : A.reciprocal=(recovered hf).reciprocal := by
      funext F
      have hh := h.preimage F
      rw [coefficient_eq hf F,reciprocal_iff hf] at hh
      exact Subtype.ext hh
    cases A
    simp only at hc hz hu ha hn hm hs hi
    subst_vars
    rfl
  · rintro rfl
    exact recovered_tests hf

theorem unique_extension (f : Family I) :
    Specified I f ↔ ∃ A : Raw I f.1, (Specified I f ∧ Tests A) ∧ ∀ B, Tests B → B=A := by
  constructor
  · intro h
    exact ⟨_,⟨h,recovered_tests h⟩,fun B => (tests_iff h B).mp⟩
  · rintro ⟨_,h,_⟩
    exact h.1

/-- Inversion is forced on both sides, and the other operations are
determined independently of a calibration. -/
include hf in
theorem inverse_laws (A : Raw I f.1) (h : Tests A) (F : Op I f.1) (hn : F≠A.base) :
    A.times F (A.reciprocal F)=A.unit ∧ A.times (A.reciprocal F) F=A.unit ∧
    ∀ G, A.times F G=A.unit → G=A.reciprocal F := by
  have hn' : ¬ Vanishes f.1 F.val := fun hz => hn (Subtype.ext
    (((vanishes_iff hf _).mp hz).trans ((vanishes_iff hf _).mp h.empty).symm))
  have hr := (h.preimage F).resolve_left (fun z => hn' z.1)
  obtain ⟨G,_,hl,_,hu⟩ := two_sided hf F.val F.property hn'
  have he := hu _ hr
  refine ⟨Subtype.ext (funext fun x => (h.product _ _ x).trans
    ((hr x).trans (h.identity x).symm)),?_,?_⟩
  · apply Subtype.ext
    funext x
    rw [h.product,he,hl,h.identity]
  · intro H hh
    exact Subtype.ext ((hu H.val (fun x => by rw [← h.product,hh,h.identity])).trans he.symm)

end Concise.NativeIntrinsicOperators
