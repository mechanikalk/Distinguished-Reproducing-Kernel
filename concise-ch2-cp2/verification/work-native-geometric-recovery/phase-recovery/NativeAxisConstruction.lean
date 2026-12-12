import NativeKernelProjection

/-! Axis arithmetic on a calibrated frame. The defining diagrams use two
projections read from the kernels and one selected return. The field is used
to verify that each diagram has precisely one solution. -/
noncomputable section
set_option genInjectivity false
set_option maxHeartbeats 1500000
namespace Concise.NativeAxisConstruction
open NativeSelection (anchor transverse diagonal point action joint_diagonal selected_axis
  overlap_pairing project_axis project_diagonal foot_iff axis_action)
open NativeKernelProjection
open NativeCompletedScalarAlgebra
open NativeCompletedPointGeometry (Point firstAxis pointNorm origin pointAdd pointNeg)
open NativeCompletedCompanionScalars (scalarAction)

def foot (a : Point) (ha : pointNorm a=1) (x : Point) : Point :=
  Classical.choose (unique_projection ha x)

theorem foot_eq (a : Point) (ha : pointNorm a=1) (x : Point) :
    foot a ha x=NativeSelection.project a x :=
  (foot_iff _ _ _ ha).mp ((kernelFoot_iff ha x _).mp
    (Classical.choose_spec (unique_projection ha x)).1)

def E := foot (point anchor) NativeCompletedPointGeometry.firstAxis_unit
def D := foot (point diagonal) ((overlap_pairing _ _).symm.trans (joint_diagonal true).1)
def R := action anchor (transverse 1)

theorem E_eq (x : Point) : E x=(x.1,0) := (foot_eq _ _ _).trans (project_axis x)
theorem D_eq (x : Point) : D x=((x.1+x.2)*(2 : Scalar)⁻¹,(x.1+x.2)*(2 : Scalar)⁻¹) :=
  (foot_eq _ _ _).trans (project_diagonal x)
theorem R_eq (x : Point) : R x=(x.2,-x.1) := by
  rw [R,axis_action,star_one]
  apply Prod.ext <;> simp only <;> grind

/-- Scalar marks are the fixed locus of the first projection. -/
abbrev Mark := {x : Point // E x=x}
def mark (a : Scalar) : Mark := ⟨(a,0),E_eq _⟩
def read (x : Mark) : Scalar := x.val.1
def unit : Mark := ⟨point anchor,E_eq _⟩
def zero : Mark := ⟨origin,E_eq _⟩

theorem mark_read (x : Mark) : mark (read x)=x :=
  Subtype.ext ((E_eq x.val).symm.trans x.property)
theorem read_mark (a : Scalar) : read (mark a)=a := rfl
theorem read_injective {x y : Mark} (h : read x=read y) : x=y :=
  (mark_read x).symm.trans ((congrArg mark h).trans (mark_read y))
theorem coords (x : Mark) : x.val=(read x,0) := (congrArg Subtype.val (mark_read x)).symm
theorem read_unit : read unit=1 := rfl
theorem read_zero : read zero=0 := rfl

def horizontal (p : Point) : Mark := ⟨E p,by rw [E_eq,E_eq]⟩
def vertical (p : Point) : Mark := horizontal (R p)

theorem horizontal_eq (p : Point) : read (horizontal p)=p.1 := by
  change (E p).1=p.1
  rw [E_eq]
theorem vertical_eq (p : Point) : read (vertical p)=p.2 := by
  rw [vertical,horizontal_eq,R_eq]

theorem unique_join (x y : Mark) :
    ∃ p, (horizontal p=x ∧ vertical p=y) ∧ ∀ q, horizontal q=x → vertical q=y → q=p := by
  refine ⟨(read x,read y),⟨read_injective (horizontal_eq _),read_injective (vertical_eq _)⟩,?_⟩
  intro q hx hy
  exact Prod.ext ((horizontal_eq q).symm.trans (congrArg read hx))
    ((vertical_eq q).symm.trans (congrArg read hy))

def join (x y : Mark) : Point := Classical.choose (unique_join x y)

theorem join_eq (x y : Mark) : join x y=(read x,read y) := by
  have h := (Classical.choose_spec (unique_join x y)).1
  exact Prod.ext ((horizontal_eq _).symm.trans (congrArg read h.1))
    ((vertical_eq _).symm.trans (congrArg read h.2))

/-- Diagonal projection of the assembled point equals diagonal projection
of the resulting axis mark. The factor of two cancels on the two sides. -/
def Sum (x y z : Mark) : Prop := D (join x y)=D z.val

theorem sum_iff (x y z : Mark) : Sum x y z ↔ read z=read x+read y := by
  unfold Sum
  rw [join_eq,coords z,D_eq,D_eq]
  simp only
  constructor
  · intro h
    have he := congrArg Prod.fst h
    simp only at he
    have ht := NativeCauchyScalars.half_doubles
    grind only
  · intro h
    rw [h]
    apply Prod.ext <;> simp only <;> grind

theorem unique_sum (x y : Mark) : ∃ z, Sum x y z ∧ ∀ t, Sum x y t → t=z :=
  ⟨mark (read x+read y),(sum_iff _ _ _).mpr rfl,fun _ h => read_injective ((sum_iff _ _ _).mp h)⟩

def add (x y : Mark) : Mark := Classical.choose (unique_sum x y)
def neg (x : Mark) : Mark := horizontal (R (R x.val))
def sub (x y : Mark) := add x (neg y)

theorem read_add (x y : Mark) : read (add x y)=read x+read y :=
  (sum_iff _ _ _).mp (Classical.choose_spec (unique_sum x y)).1
theorem read_neg (x : Mark) : read (neg x)= -read x := by
  rw [neg,horizontal_eq,R_eq,R_eq]
  rfl
theorem read_sub (x y : Mark) : read (sub x y)=read x-read y := by
  rw [sub,read_add,read_neg]
  rfl

def operatorFor (x : Mark) (F : Point → Point) : Prop :=
  Compatible K F ∧ F unit.val=x.val

theorem operator_iff (x : Mark) (F : Point → Point) :
    operatorFor x F ↔ F=scalarAction (read x) := by
  constructor
  · rintro ⟨hf,hu⟩
    obtain ⟨a,rfl,_⟩ := (NativeSelection.observable_iff _).mp ((compatible_iff _).mp hf)
    have h := congrArg Prod.fst hu
    change a*1=read x at h
    rw [show a=read x by grind]
  · intro h
    subst F
    refine ⟨(compatible_iff _).mpr (NativeSelection.scalar_observable _),?_⟩
    rw [coords x]
    change (read x*1,read x*0)=(read x,0)
    apply Prod.ext <;> simp only <;> grind

theorem unique_operator (x : Mark) :
    ∃ F, operatorFor x F ∧ ∀ G, operatorFor x G → G=F :=
  ⟨_,(operator_iff _ _).mpr rfl,fun _ h => (operator_iff _ _).mp h⟩

def operator (x : Mark) := Classical.choose (unique_operator x)
def mul (x y : Mark) : Mark := horizontal (operator x y.val)
def power (x : Mark) : Nat → Mark
  | 0 => unit
  | n+1 => mul (power x n) x

theorem operator_eq (x : Mark) : operator x=scalarAction (read x) :=
  (operator_iff _ _).mp (Classical.choose_spec (unique_operator x)).1
theorem read_mul (x y : Mark) : read (mul x y)=read x*read y := by
  rw [mul,horizontal_eq,operator_eq]
  rfl
theorem read_power (x : Mark) (n : Nat) : read (power x n)=read x^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power,read_mul,ih]; rfl

theorem operator_mul (x y : Mark) (p : Point) : operator (mul x y) p=operator x (operator y p) := by
  rw [operator_eq,operator_eq,operator_eq,read_mul,NativeCompletedCompanionScalars.scalarAction_mul]

end Concise.NativeAxisConstruction
