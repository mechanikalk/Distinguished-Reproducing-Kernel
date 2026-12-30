import BCvReflect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- Label each column by the cubic value on the opposite column. -/
def BCvReverse (Q : X → X → Prop) (e o A B p y t : X) : Prop :=
  ∃ x, rc_count Q e o x ∧ Smaller Q e o x p ∧ BCvFlip Q e o p x y ∧
    BCvValue Q e o A B p x t

/-- The reflected label is determined by the two original uniqueness
    tests, first on the opposite column and then on its cubic value. -/
theorem bcv_reverse (w : rw_marked Q e o f M D P) (hp : CountPrime Q e o p)
    (hA : Whole Q e o A) (hB : Whole Q e o B) :
    BCvRange Q e o p (BCvReverse Q e o A B p) := by
  have src := bcv_value w hp hA hB
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,xp,yx⟩ := bcv_flip w hp hy
    obtain ⟨t,ht,tp,xt⟩ := src.1 x hx
    exact ⟨t,ht,tp,x,hx,xp,bcv_flip_swap w yx,xt⟩
  · rintro y t u ht hu tp up ⟨x,hx,xp,xy,xt⟩ ⟨z,hz,zp,zy,zu⟩
    have zx := bcv_flip_unique w hp hz hx zp xp (bcv_flip_swap w zy) (bcv_flip_swap w xy)
    exact src.2.1 x t u ht hu tp up xt (bcv_value_move w zu zx am_refl)
  rintro y z t u ⟨x,hx,xp,xy,xt⟩ yz tu
  exact ⟨x,hx,xp,bcv_flip_move w xy am_refl yz,bcv_value_move w xt am_refl tu⟩

/-- At reflected label t the same grid tests ordinates at 2B−t.
    Only the label t is required to lie below the prime. -/
theorem bcv_reversed (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (sq : am_mul Q e o p p m) (BB : IntrinsicSum Q B B E)
    (ht : rc_count Q e o t) (tp : Smaller Q e o t p) (tr : IntrinsicSum Q t r E)
    (test : ∀ i, rc_count Q e o i → ¬ SameRow Q i o → Within Q e o i m →
      (C i ↔ BUHit Q e o A B p i ∧ BCvOn Q e o p (BCvReverse Q e o A B p) i t)) :
    BCvTable Q e o p m C (fun x y =>
      BCvReverse Q e o A B p x t ∧ BCvRoot Q e o p y r) := by
  intro i x y hi ni im cell
  obtain ⟨hx,hy,_,_⟩ := bcv_limits w hp sq hi ni im cell
  have eq := test i hi ni im
  have probe : BCvReverse Q e o A B p x t → (BUHit Q e o A B p i ↔ BCvRoot Q e o p y r) := by
    rintro ⟨z,hz,_,zx,zt⟩
    have xr := bcv_reflect w hp hA hB BB hz hx zx zt tr
    exact (bu_cell w hA hB hp cell).trans (bcv_probe w hp hA hB hx hy xr)
  constructor
  · intro yes
    obtain ⟨hit,_,_,u,_,other,ut⟩ := eq.mp yes
    have ux := (bq_cell_unique w hp.1 other cell am_refl).1
    have xt := (bcv_reverse w hp hA hB).2.2 u x t t ut ux am_refl
    exact ⟨xt,(probe xt).mp hit⟩
  rintro ⟨xt,yr⟩
  exact eq.mpr ⟨(probe xt).mpr yr,ht,tp,x,y,cell,xt⟩

#print axioms BCvReverse
#print axioms bcv_reverse
#print axioms bcv_reversed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
