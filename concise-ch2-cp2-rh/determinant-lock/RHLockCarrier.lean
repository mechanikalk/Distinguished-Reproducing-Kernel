import RHLockThird
import RHLockFour

set_option autoImplicit false
set_option genInjectivity false

noncomputable section
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open TracePivot

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}
variable {w : rw_marked Q e o f M D P}

local infix:50 " ≐ " => TracePivot.eqv
local infixl:65 " +ᵣ " => TracePivot.add
local infixl:70 " *ᵣ " => TracePivot.mul

/-- Use only the zero and the cube roots of unity on the recovered axis. -/
def carrier (x : Scalar w) := (x ≐ zero w) ∨ (cube (recovered w) x ≐ unit w)

/-- Addition on this four-point set. Two distinct nonzero points
    determine the third by the zero sum of all three in the ambient axis. -/
def finiteSum (x y t : Scalar w) :=
  ((x ≐ zero w) → (t ≐ y)) ∧ ((y ≐ zero w) → (t ≐ x)) ∧ ((x ≐ y) → (t ≐ zero w)) ∧
    (¬ (x ≐ zero w) → ¬ (y ≐ zero w) → ¬ (x ≐ y) → (x +ᵣ y +ᵣ t ≐ zero w))

/-- An encoding is a bijection onto the four rows, up to row equality.
    The two nonreal names are allowed to exchange places. -/
def encodes (F : Four → Scalar w) :=
  (F .z ≐ zero w) ∧ (F .u ≐ unit w) ∧
  (∀ i j, (F i ≐ F j) ↔ i = j) ∧
  (∀ x, carrier x ↔ ∃ i, x ≐ F i) ∧
  (∀ i j, F (four.mul i j) ≐ F i *ᵣ F j) ∧
  (∀ i, F (four.bar i) ≐ conjugate (F i)) ∧
  (∀ i j x, finiteSum (F i) (F j) x ↔ x ≐ F (four.add i j))

theorem sum_table (F : Four → Scalar w) (fz : F .z ≐ zero w)
    (inj : ∀ i j, (F i ≐ F j) → i = j)
    (sum : F .a +ᵣ F .b +ᵣ F .u ≐ zero w) (i j : Four) (x : Scalar w) :
    finiteSum (F i) (F j) x ↔ x ≐ F (four.add i j) := by
  have ij : i = .z ∨ j = .z ∨ i = j ∨ (i ≠ .z ∧ j ≠ .z ∧ i ≠ j) := by
    cases i <;> cases j <;> first
      | exact .inl rfl
      | exact .inr (.inl rfl)
      | exact .inr (.inr (.inl rfl))
      | exact .inr (.inr (.inr ⟨fun h => (by cases h),fun h => (by cases h),fun h => (by cases h)⟩))
  have last (h : i ≠ .z) (k : j ≠ .z) (ne : i ≠ j) :
      F i +ᵣ F j +ᵣ F (four.add i j) ≐ zero w := by
    have swap {a b c : Scalar w} (eq : a +ᵣ b +ᵣ c ≐ zero w) :
        b +ᵣ a +ᵣ c ≐ zero w := chain (ac (acomm _ _) (refl c)) eq
    have turn {a b c : Scalar w} (eq : a +ᵣ b +ᵣ c ≐ zero w) :
        c +ᵣ a +ᵣ b ≐ zero w := chain (aa _ _ _) (chain (acomm _ _) eq)
    cases i <;> cases j <;> first
      | exact (h rfl).elim
      | exact (k rfl).elim
      | exact (ne rfl).elim
      | exact sum
      | exact swap sum
      | exact turn sum
      | exact turn (swap sum)
      | exact swap (turn sum)
      | exact swap (turn (swap sum))
  constructor
  · intro t
    rcases ij with rfl|rfl|rfl|⟨h,k,ne⟩
    · exact t.1 fz
    · cases i <;> exact t.2.1 fz
    · cases i <;> exact chain (t.2.2.1 (refl _)) (rev fz)
    exact add_cancel (chain (t.2.2.2
      (fun eq => h (inj _ _ (chain eq (rev fz)))) (fun eq => k (inj _ _ (chain eq (rev fz))))
      (fun eq => ne (inj _ _ eq))) (rev (last h k ne)))
  intro eq
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    have h := inj i .z (chain t (rev fz))
    cases h
    exact eq
  · intro t
    have h := inj j .z (chain t (rev fz))
    cases h
    cases i <;> exact eq
  · intro t
    have h := inj i j t
    cases h
    cases i <;> exact chain eq fz
  intro h k ne
  apply chain (ac (refl _) eq)
  exact last (fun e => h (e.symm ▸ fz)) (fun e => k (e.symm ▸ fz))
    (fun e => ne (by cases e; exact refl _))

theorem cube_inverse {x y : Scalar w} (t : cube (recovered w) x ≐ unit w)
    (p : x *ᵣ y ≐ unit w) : y ≐ conjugate x := by
  obtain ⟨a,ha⟩ := x.total
  have sixth_eq : sixth (recovered w) x ≐ unit w := chain (mc t t) (mu _)
  have ph : x *ᵣ conjugate x ≐ unit w :=
    ((root_iff ha).mpr ((sixth_iff ha).mp sixth_eq)).1
  have live : ¬ x ≐ zero w := by
    intro h
    have z := chain (rev p) (chain (mc h (refl y)) (TracePivot.mz _))
    exact am_one_live w (z _ _ (unit_rep w) (zero_rep w))
  exact mul_cancel live (chain p (rev ph))

/-- The multiplication and conjugation tables are inherited. The
    characteristic-two sum is computed by finiteSum on the same four rows. -/
theorem recovered_four (w : rw_marked Q e o f M D P) :
    ∃ F : Four → Scalar w, encodes F := by
  obtain ⟨a,b,h1,h2,ab,s,au,bu,ne,all⟩ := third_points w
  have ba := chain (mcomm _ _) ab
  have acube : cube (recovered w) a ≐ unit w := chain (mc (refl a) h1) ab
  have bcube : cube (recovered w) b ≐ unit w := chain (mc (refl b) h2) ba
  have one : ¬ unit w ≐ zero w := fun h => am_one_live w (h _ _ (unit_rep w) (zero_rep w))
  have na : ¬ a ≐ zero w := fun h => one (chain (rev ab) (chain (mc h (refl b)) (mz _)))
  have nb : ¬ b ≐ zero w := fun h => one (chain (rev ba) (chain (mc h (refl a)) (mz _)))
  let F := Four.rec (motive:=fun _ => Scalar w) (zero w) (unit w) a b
  have inj (i j : Four) (h : F i ≐ F j) : i = j := by
    cases i <;> cases j <;> first
      | rfl
      | exact (one h).elim
      | exact (one (rev h)).elim
      | exact (na h).elim
      | exact (na (rev h)).elim
      | exact (nb h).elim
      | exact (nb (rev h)).elim
      | exact (au h).elim
      | exact (au (rev h)).elim
      | exact (bu h).elim
      | exact (bu (rev h)).elim
      | exact (ne h).elim
      | exact (ne (rev h)).elim
  refine ⟨F,refl _,refl _,fun i j => ⟨inj i j,fun h => by cases h; exact refl _⟩,
    ?_,?_,?_,sum_table F (refl _) inj s⟩
  · intro x
    constructor
    · rintro (h|h)
      · exact ⟨.z,h⟩
      rcases all x h with t|t|t
      · exact ⟨.u,t⟩
      · exact ⟨.a,t⟩
      exact ⟨.b,t⟩
    rintro ⟨i,h⟩
    have c : cube (recovered w) x ≐ cube (recovered w) (F i) := mc h (mc h h)
    cases i with
    | z => exact .inl h
    | u => exact .inr (chain c (chain (mu _) (mu _)))
    | a => exact .inr (chain c acube)
    | b => exact .inr (chain c bcube)
  · intro i j
    apply rev
    cases i <;> cases j <;> first
      | exact mz _
      | exact TracePivot.zm _
      | exact mu _
      | exact TracePivot.um _
      | exact h1
      | exact h2
      | exact ab
      | exact ba
  intro i
  cases i with
  | z => exact rev (recovered w).bzero
  | u => exact rev (recovered w).bone
  | a => exact cube_inverse acube ab
  | b => exact cube_inverse bcube ba

#print axioms carrier
#print axioms finiteSum
#print axioms encodes
#print axioms sum_table
#print axioms cube_inverse
#print axioms recovered_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Lock
