import NativeGeometricRecovery

/-! Remove the unit-anchor test from the variable-dimensional search.
Even chart self-mapping is unnecessary for the forward implication.
Balance plus exact return leaves precisely dimensions zero and two.
A single nonconstant kernel sample separates the branches. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeJointDimension
open NativeSelection
open NativeCompletedScalarAlgebra
variable {m : Nat}

/-- Variation can be stated entirely with observations and no chosen origin. -/
def Varies (sign : Bool) (m : Nat) : Prop :=
  ∃ x y p q : ChartPoint sign m, canonical sign m x y ≠ canonical sign m p q

theorem varies_iff (sign : Bool) (m : Nat) : Varies sign m ↔ m≠0 := by
  constructor
  · rintro ⟨x,y,p,q,h⟩ rfl
    have he (a b : ChartPoint sign 0) : a=b := Subtype.ext (funext fun i => Fin.elim0 i)
    exact h (by rw [he x p,he y q])
  · intro hm
    let i : Fin m := ⟨0,by omega⟩
    have hn : axis i 1≠zeroVec m := by
      intro h
      have he := congrFun h i
      simp only [axis,if_true,zeroVec] at he
      exact zero_ne_one he.symm
    obtain ⟨q,y,hx,hy,h⟩ := separating_probe sign (axis i 1) hn
    exact ⟨⟨_,hx⟩,⟨_,hy⟩,⟨_,zero_chart sign m⟩,⟨_,hy⟩,fun he =>
      h (he.trans (kernel_zero sign y))⟩

theorem one_null (u v x : Vec 1) (ht : generatorTrace u v=0) :
    generator u v x=zeroVec 1 := by
  have hh := balanced u v ht
  funext i
  have hi : i=0 := by omega
  subst i
  simp only [generator,pairTrace,overlap,sum,zeroVec] at hh ⊢
  grind only

theorem zero_or_two (sign : Bool) (u v : Vec m)
    (ht : generatorTrace u v=0) (hr : Returns sign u v) : m=0 ∨ m=2 := by
  match m with
  | 0 => exact Or.inl rfl
  | 1 =>
    let e : Vec 1 := fun _ => 1
    have he := no_null_vector sign u v hr e (one_null u v e ht)
    exact False.elim (zero_ne_one (congrFun he 0).symm)
  | 2 => exact Or.inr rfl
  | n+3 =>
    obtain ⟨x,hx,he⟩ := null_above_two n u v ht
    exact False.elim (hx (no_null_vector sign u v hr x he))

theorem zero_branch :
    generatorTrace (zeroVec 0) (zeroVec 0)=0 ∧
    ∀ sign, Admits sign (zeroVec 0) (zeroVec 0) := by
  refine ⟨rfl,admits_of_isometry _ _ ?_⟩
  intro x y
  rfl

theorem two_branch :
    generatorTrace anchor (transverse 1)=0 ∧ ∀ sign, Admits sign anchor (transverse 1) :=
  ⟨(selected_axis true 1 NativeCompletedPointGeometry.one_phase_unit).2.1,
    fun sign => (selected_axis sign 1 NativeCompletedPointGeometry.one_phase_unit).2.2⟩

theorem return_search (sign : Bool) (m : Nat) :
    (∃ u v : Vec m, generatorTrace u v=0 ∧ Returns sign u v) ↔ m=0 ∨ m=2 := by
  constructor
  · rintro ⟨u,v,ht,hr⟩
    exact zero_or_two sign u v ht hr
  · rintro (rfl|rfl)
    · exact ⟨_,_,zero_branch.1,((admits_iff _ _ _).mp (zero_branch.2 sign)).2⟩
    · exact ⟨_,_,two_branch.1,((admits_iff _ _ _).mp (two_branch.2 sign)).2⟩

def BalancedDual (u v : Vec m) : Prop :=
  generatorTrace u v=0 ∧ ∀ sign, Admits sign u v

theorem dual_search (m : Nat) :
    (∃ u v : Vec m, BalancedDual u v) ↔ m=0 ∨ m=2 := by
  constructor
  · rintro ⟨u,v,ht,ha⟩
    exact zero_or_two true u v ht ((admits_iff _ _ _).mp (ha true)).2
  · rintro (rfl|rfl)
    · exact ⟨_,_,zero_branch⟩
    · exact ⟨_,_,two_branch⟩

theorem varying_dual (sign : Bool) (m : Nat) :
    ((∃ u v : Vec m, BalancedDual u v) ∧ Varies sign m) ↔ m=2 := by
  rw [dual_search,varies_iff]
  omega

/-- The variation is observed at the very same state whose predecessor
returns the kernel. No normalized anchor is a premise. -/
theorem dimension_from_samples {S : Type} {sign : Bool} {u v : Vec m}
    {k : S → ChartKernel sign m} {extra : S → Prop} {next : S → S}
    (D : NativeSelection.Domain sign u v k extra next) {s : S} (hs : D.admitted s)
    (ht : generatorTrace u v=0)
    {x y p q : ChartPoint sign m} (h : k s x y ≠ k s p q) : m=2 := by
  rw [(D.carries s hs).1] at h
  have ha : Admits sign u v := ⟨S,k,extra,next,D,s,hs⟩
  exact (zero_or_two sign u v ht ((admits_iff _ _ _).mp ha).2).resolve_left
    ((varies_iff sign m).mp ⟨x,y,p,q,h⟩)

end Concise.NativeJointDimension
