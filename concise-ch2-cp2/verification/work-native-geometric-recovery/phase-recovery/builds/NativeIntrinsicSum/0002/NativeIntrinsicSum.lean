import NativeSelectedEvents

/-! Addition on points, with no choice of axis in the two tests.
A neutral constant row and compatibility with all event projections
determine an arbitrary binary operation. Each test separately admits
a different answer. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIntrinsicSum
open NativeKernelProjection
open NativeAxisConstruction (ConstantRow zero_iff pointSum pointSum_eq)
open NativeSelection (project foot_iff project_axis project_diagonal point anchor diagonal
  joint_diagonal overlap_pairing)
open NativeJointSigned (Input direction direction_unit frameInput Family Specified)
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point pointAdd origin pointNorm one_phase_unit firstAxis_unit pairing)
abbrev Operation := Point → Point → Point
variable {I : Type} {B : Operation}

def Neutral (k : Kernels) (B : Operation) : Prop :=
  ∀ z, ConstantRow k z → ∀ x, B x z=x ∧ B z x=x

def Projects (I : Type) (k : Kernels) (B : Operation) : Prop :=
  ∀ face (s : Input face I) x y u v, KernelFoot k (direction s) x u →
    KernelFoot k (direction s) y v → KernelFoot k (direction s) (B x y) (B u v)

theorem projects_iff (I : Type) (B : Operation) :
    Projects I K B ↔ ∀ a, pointNorm a=1 → ∀ x y,
      B (project a x) (project a y)=project a (B x y) := by
  constructor
  · intro h a ha x y
    let s := frameInput true 1 one_phase_unit a ha (fun _ : I => origin)
    have hp (z : Point) := (kernelFoot_iff ha z _).mpr ((foot_iff _ _ _ ha).mpr rfl)
    exact (foot_iff _ _ _ ha).mp ((kernelFoot_iff ha _ _).mp (h true s x y _ _ (hp x) (hp y)))
  · intro h face s x y u v hu hv
    have ha := direction_unit s
    rw [kernelFoot_iff ha,foot_iff _ _ _ ha] at hu hv ⊢
    rw [hu,hv]
    exact h _ ha _ _

theorem projects_add (I : Type) : Projects I K pointAdd := by
  apply (projects_iff I _).mpr
  intro a _ x y
  apply Prod.ext <;> simp only [project,pointAdd,pairing] <;> grind only

theorem neutral_add : Neutral K pointAdd := by
  intro z hz x
  have h : z=origin := (zero_iff _).mp hz
  rw [h]
  constructor <;> apply Prod.ext <;> simp only [pointAdd,origin] <;> grind only

def second : Point := (0,1)
theorem second_unit : pointNorm second=1 := by
  simp only [second,pointNorm,pairing,star_zero,star_one]
  grind only

theorem project_second (x : Point) : project second x=(0,x.2) := by
  apply Prod.ext <;> simp only [second,project,pairing,star_zero,star_one] <;> grind only

theorem components (hp : Projects I K B) (x y : Point) :
    B (x.1,0) (y.1,0)=((B x y).1,0) ∧ B (0,x.2) (0,y.2)=(0,(B x y).2) := by
  have h := (projects_iff _ _).mp hp
  have hx := h (point anchor) firstAxis_unit x y
  have hy := h second second_unit x y
  rw [project_axis,project_axis,project_axis] at hx
  rw [project_second,project_second,project_second] at hy
  exact ⟨hx,hy⟩

theorem cross (hn : Neutral K B) (hp : Projects I K B) (a b : Scalar) :
    B (a,0) (0,b)=(a,b) := by
  have hz : ConstantRow K origin := (zero_iff _).mpr rfl
  obtain ⟨hx,hy⟩ := components hp (a,0) (0,b)
  have ha := congrArg Prod.fst (hx.symm.trans (hn origin hz (a,0)).1)
  have hb := congrArg Prod.snd (hy.symm.trans (hn origin hz (0,b)).2)
  exact Prod.ext ha hb

theorem on_diagonal (hn : Neutral K B) (hp : Projects I K B) (a b : Scalar) :
    B (a,a) (b,b)=(a+b,a+b) := by
  have hd : pointNorm (point diagonal)=1 := (overlap_pairing _ _).symm.trans (joint_diagonal true).1
  have h := (projects_iff _ _).mp hp _ hd (a+a,0) (0,b+b)
  rw [cross hn hp,project_diagonal,project_diagonal,project_diagonal] at h
  have ht := NativeCauchyScalars.half_doubles
  have hh (u : Scalar) : (u+u)*(2 : Scalar)⁻¹=u := by grind only
  simp only at h
  rw [show a+a+0=a+a by grind,show 0+(b+b)=b+b by grind,
    show a+a+(b+b)=a+b+(a+b) by grind,hh,hh,hh] at h
  exact h

theorem forced (hn : Neutral K B) (hp : Projects I K B) : B=pointAdd := by
  funext x y
  have hx := (components hp x y).1
  have hy := (components hp x y).2
  have hd (a b : Scalar) := components hp (a,a) (b,b)
  have h₁ := (hd x.1 y.1).1
  have h₂ := (hd x.2 y.2).2
  rw [on_diagonal hn hp] at h₁ h₂
  have ha := congrArg Prod.fst (hx.symm.trans h₁)
  have hb := congrArg Prod.snd (hy.symm.trans h₂)
  exact Prod.ext ha hb

theorem sum_iff (f : Family I) (hf : Specified I f) (B : Operation) :
    (Neutral f.1 B ∧ Projects I f.1 B) ↔ B=pointSum := by
  rw [NativeJointSigned.specified_eq_selected f hf,
    show pointSum=pointAdd from funext fun x => funext (pointSum_eq x)]
  exact ⟨fun h => forced h.1 h.2,fun h => h.symm ▸ And.intro neutral_add (projects_add I)⟩

theorem separate (I : Type) :
    (∃ B, Projects I K B ∧ ¬ Neutral K B) ∧
    (∃ B, Neutral K B ∧ ¬ Projects I K B) := by
  classical
  have ho : ConstantRow K origin := (zero_iff _).mpr rfl
  have hn : origin ≠ point anchor := fun he => NativeCauchyScalars.zero_ne_one (congrArg Prod.fst he)
  refine ⟨⟨fun x _ => x,(projects_iff I _).mpr (fun _ _ _ _ => rfl),
    fun h => hn (h origin ho (point anchor)).2⟩,?_⟩
  let B : Operation := fun x y => if x=origin then y else x
  have hb : Neutral K B := by
    intro z hz x
    have he : z=origin := (zero_iff _).mp hz
    subst z
    by_cases h : x=origin <;> simp [B,h]
  refine ⟨B,hb,fun h => ?_⟩
  have he := cross hb h 1 1
  have hne : ((1,0) : Point) ≠ origin := Ne.symm hn
  rw [show B (1,0) (0,1)=(1,0) from if_neg hne] at he
  exact NativeCauchyScalars.zero_ne_one (congrArg Prod.snd he)

end Concise.NativeIntrinsicSum
