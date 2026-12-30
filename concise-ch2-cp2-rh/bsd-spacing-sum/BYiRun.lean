import BYiPeak
import BYiBand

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
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- A contributing spacing with an actual endpoint of its interpolation.
    The amount is the spacing times its signed contribution. -/
def BYiPick (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n h k s z : X) : Prop :=
  rc_count Q e o s ∧ ¬ SameRow Q s o ∧ ¬ SameRow Q s e ∧ Within Q e o s n ∧ BSpAvoid Q e o h s ∧
  ∃ v x, BKAt Q e o F n s v ∧ am_mul Q e o k v x ∧ rc_count Q e o x ∧ ¬ SameRow Q x o ∧
    am_mul Q e o s x z ∧
    ∃ i a u y b, rc_count Q e o i ∧ ¬ SameRow Q i o ∧
      am_mul Q e o s i a ∧ Within Q e o a n ∧ BOTotal Q e o F i u ∧
      am_mul Q e o k u y ∧ rc_count Q e o y ∧ ¬ SameRow Q y o ∧
      am_mul Q e o s y b ∧ Within Q e o x b ∧
      (∃ q r, CountDivision Q e o s n q r ∧ (SameRow Q i q ∨ IntrinsicSum Q i e q))

/-- Start empty. Every new spacing is at least twice the preceding one.
    All contributions are read at the one endpoint n. -/
def BYiRun (Q : X → X → Prop) (e o : X) (F : X → X → Prop) (n h k s z : X) : Prop :=
  ∀ R : X → X → Prop, R o o →
    (∀ d a b m x y, R d a → IntrinsicSum Q d d b → Within Q e o b m →
      BYiPick Q e o F n h k m x → IntrinsicSum Q a x y → R m y) → R s z

theorem byi_empty : BYiRun Q e o F n h k o o := fun _ base _ => base

theorem byi_pick (w : rw_marked Q e o f M D P) (data : BOData Q e o F)
    (hk : Whole Q e o k) (hn : rc_count Q e o n)
    (hs : rc_count Q e o s) (ns : ¬ SameRow Q s o) (sn : Within Q e o s n)
    (rest : BLRest Q e o F (BSpRough Q e o h (BAOnes Q e)) n s u)
    (ku : am_mul Q e o k u x) (hx : rc_count Q e o x) (nx : ¬ SameRow Q x o)
    (sx : am_mul Q e o s x z) : BYiPick Q e o F n h k s z := by
  have nu : ¬ SameRow Q u o := fun uo => nx ((am_zero w ku).mpr (.inr uo))
  obtain ⟨ne,a,v,hit,read,av⟩ := rest.resolve_left (fun miss => nu miss.2)
  obtain ⟨keep,ae⟩ := hit.resolve_left (fun miss => nu ((am_zero w av).mpr (.inl miss.2)))
  have kv := am_move w ku am_refl (am_congr w av am_one_left ae am_refl) am_refl
  exact ⟨hs,ns,ne,sn,keep,v,x,read,kv,hx,nx,sx,byi_peak w data hk hn hs ns read kv hx nx⟩

theorem byi_more (prev : BYiRun Q e o F n h k d a)
    (dd : IntrinsicSum Q d d b) (bm : Within Q e o b m)
    (hit : BYiPick Q e o F n h k m x) (ax : IntrinsicSum Q a x y) :
    BYiRun Q e o F n h k m y :=
  fun R base step => step d a b m x y (prev R base step) dd bm hit ax

#print axioms BYiPick
#print axioms BYiRun
#print axioms byi_empty
#print axioms byi_pick
#print axioms byi_more
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
