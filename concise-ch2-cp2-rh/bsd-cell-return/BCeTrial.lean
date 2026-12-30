import BCeFit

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

/-- Try successive enlargements with the original span rule. The
    ordinate is recorded but no equation is checked at this stage. -/
def BCeTrial (Q : X → X → Prop) (e o A B i : X) (C : X → Prop) (F : X → X → Prop) : Prop :=
  ∀ R : X → (X → Prop) → (X → X → Prop) → Prop,
    (∀ j, SameRow Q j o → R j (fun _ => False) (fun _ _ => False)) →
    (∀ j k H U x y, R j H U → IntrinsicSum Q j e k → BUFree Q e o A B H x →
      R k (BUSpan Q e o A B H x) (BVInsert Q U x y)) → R i C F

theorem bce_trial (pick : BVPick Q e o A B i C F) : BCeTrial Q e o A B i C F :=
  fun R start step => pick R start (fun j k H U x y prev jk _ => step j k H U x y prev jk)

theorem bce_list
    (trial : BCeTrial Q e o A B i C F)
    (inside : ∀ x y, F x y → BCeIn Q e o r x y) : BCeList Q e o r i F := by
  refine (trial (fun j H U =>
    (∀ x y a, U x y → SameRow Q x a → H a) ∧
    ((∀ x y, U x y → BCeIn Q e o r x y) → BCeList Q e o r j U)) ?_ ?_).2 inside
  · exact fun _ jo => ⟨fun _ _ _ h => h.elim,fun _ _ base _ => base _ jo⟩
  rintro j k H U x y ⟨sub,prev⟩ jk free
  refine ⟨?_,?_⟩
  · rintro a b z (old|⟨ax,_⟩) az
    · exact bu_old (sub a b z old az)
    exact fun _ closed _ seed => closed.2.1 x z seed (am_trans (am_rev ax) az)
  intro all R base step
  exact step j k U x y (prev (fun a b old => all a b (.inl old)) R base step)
    jk (all x y (.inr ⟨am_refl,am_refl⟩))
    (fun a b hit xa _ => free.1 (sub a b x hit (am_rev xa)))

theorem bce_restore (trial : BCeTrial Q e o A B i C F)
    (pts : ∀ x y, F x y → BUPoint Q e o A B x y) : BVPick Q e o A B i C F := by
  refine trial (fun j H U => (∀ x y, U x y → BUPoint Q e o A B x y) →
    BVPick Q e o A B j H U) (fun _ jo _ _ base _ => base _ jo) ?_ pts
  intro j k H U x y prev jk free all R base step
  exact step j k H U x y (prev (fun a b old => all a b (.inl old)) R base step)
    jk (all x y (.inr ⟨am_refl,am_refl⟩)) free

/-- The one final sum replaces every point and grid-hit premise in
    the trial at once. The same ordered span and signed marks return. -/
theorem bce_pick (w : rw_marked Q e o f M D P)
    (hr : rc_count Q e o r) (ar : Box Q e o A r) (br : Box Q e o B r)
    (mask : BUMask Q e o A B h)
    (hp : CountPrime Q e o p) (ph : ¬ CountDvd Q e o p h) (wide : BCeWide Q e o r p)
    (trial : BCeTrial Q e o A B i C F)
    (inside : ∀ x y, F x y → BCeIn Q e o r x y)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) j G) :
    BVPick Q e o A B i C F ↔ BCeFit Q e o A B p j i F (BOTotal Q e o G) := by
  have fit := bce_fit w hr ar br mask hp ph wide (bce_list trial inside) path
  exact ⟨fun pick => fit.mpr (fun _ _ => bpo_member w (bv_forget w pick).2.1),
    fun test => bce_restore trial (fit.mp test)⟩

#print axioms BCeTrial
#print axioms bce_trial
#print axioms bce_list
#print axioms bce_restore
#print axioms bce_pick
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
