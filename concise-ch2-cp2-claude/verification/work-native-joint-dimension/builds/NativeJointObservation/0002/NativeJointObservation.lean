import NativeJointCounterexamples

/-! Relate the residual branch to observable distinctions. Writing a
constant scalar in an indexed section and distinguishing two points by
one proposition have different consequences in the zero-dimensional chart. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeJointDimension
open NativeSelection
open NativeCompletedScalarAlgebra
variable {m : Nat} {sign : Bool}

def Distinguishes (P : ChartPoint sign m → Prop) : Prop := ∃ x y, P x ∧ ¬ P y
def ReadsOne (y : ChartPoint sign m) (x : ChartPoint sign m) : Prop :=
  canonical sign m x y=1

def center (sign : Bool) (m : Nat) : ChartPoint sign m := ⟨_,zero_chart sign m⟩

theorem one_at_center (y : ChartPoint sign m) : ReadsOne y (center sign m) :=
  kernel_zero sign y.val

theorem zero_unique (x y : ChartPoint sign 0) : x=y :=
  Subtype.ext (funext fun i => Fin.elim0 i)

theorem zero_constant (x y : ChartPoint sign 0) : canonical sign 0 x y=1 := by
  rw [zero_unique x (center sign 0)]
  exact one_at_center y

theorem distinguishing_reading (sign : Bool) (m : Nat) :
    (∃ y : ChartPoint sign m, Distinguishes (ReadsOne y)) ↔ Varies sign m := by
  constructor
  · rintro ⟨y,x,z,hx,hz⟩
    exact ⟨z,y,x,y,fun he => hz (he.trans hx)⟩
  · rintro ⟨x,y,p,q,h⟩
    by_cases hx : ReadsOne y x
    · exact ⟨q,center sign m,p,one_at_center q,fun hp => h (Eq.trans hx (Eq.symm hp))⟩
    · exact ⟨y,center sign m,x,one_at_center y,hx⟩

theorem distinguishing_proposition (sign : Bool) (m : Nat) :
    (∃ P : ChartPoint sign m → Prop, Distinguishes P) ↔ Varies sign m := by
  constructor
  · rintro ⟨P,x,y,hx,hy⟩
    apply (varies_iff sign m).mpr
    intro he
    subst m
    exact hy (zero_unique x y ▸ hx)
  · intro hv
    obtain ⟨y,hy⟩ := (distinguishing_reading sign m).mpr hv
    exact ⟨ReadsOne y,hy⟩

/-- The same result holds for a single observable proposition in one
chart, even if the sign of the chart return differs. -/
theorem dimension_of_distinction {other : Bool} (u v : Vec m)
    (ht : generatorTrace u v=0) (hr : Returns sign u v)
    (P : ChartPoint other m → Prop) (hP : Distinguishes P) : m=2 :=
  (zero_or_two _ u v ht hr).resolve_left
    ((varies_iff _ _).mp ((distinguishing_proposition _ _).mp ⟨P,hP⟩))

theorem selection_by_one_test (sign : Bool) (m : Nat) :
    ((∃ u v : Vec m, BalancedDual u v) ∧
     (∃ y : ChartPoint sign m, Distinguishes (ReadsOne y))) ↔ m=2 := by
  rw [distinguishing_reading,varying_dual]

/-- Even in dimension zero one can label arbitrarily many singleton rows
by natural numbers. Their values distinguish labels while all points agree.
This is a storage statement about the chart, with no internal checker premise. -/
def row (sign : Bool) (m n : Nat) (x : ChartPoint sign m) : Scalar :=
  (n : Scalar)*canonical sign m x (center sign m)

theorem zero_storage (sign : Bool) :
    (∀ n (x : ChartPoint sign 0), row sign 0 n x=(n : Scalar)) ∧
    (∀ n k, row sign 0 n=row sign 0 k → n=k) ∧
    ¬∃ P : ChartPoint sign 0 → Prop, Distinguishes P := by
  have hs (n : Nat) (x : ChartPoint sign 0) : row sign 0 n x=(n : Scalar) := by
    rw [row,zero_constant]
    grind only
  refine ⟨hs,?_,fun h => (varies_iff _ _).mp ((distinguishing_proposition _ _).mp h) rfl⟩
  intro n k h
  have he := congrFun h (center sign 0)
  rw [hs,hs] at he
  have hc := NativeCauchyScalars.embed_injective he
  exact Rat.natCast_inj.mp (congrArg NativeGaussianRational.Scalar.re hc)

end Concise.NativeJointDimension
