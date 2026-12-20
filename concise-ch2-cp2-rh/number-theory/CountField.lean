import RHZonalRational

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

/-- Start with the zero and unit rows. Close under sums, negatives,
    products and inversion away from zero. No counting predicate,
    orientation or choice of representatives occurs in this test. -/
def UnitField (Q : X → X → Prop) (e o x : X) : Prop :=
  ∀ S : X → Prop, S o → S e →
    (∀ a b c, S a → S b → IntrinsicSum Q a b c → S c) →
    (∀ a b, S a → IntrinsicSum Q a b o → S b) →
    (∀ a b c, S a → S b → am_mul Q e o a b c → S c) →
    (∀ a b, S a → (¬ SameRow Q a o) → am_mul Q e o a b e → S b) → S x

/-- If d x = n and x y = 1, then n² y = n d. The square supplies
    a nonzero counting denominator even when n is negative. -/
theorem count_reciprocal (w : rw_marked Q e o f M D P)
    (hx : ZRational Q e o x) (nx : ¬ SameRow Q x o)
    (xy : am_mul Q e o x y e) : ZRational Q e o y := by
  obtain ⟨d,n,hd,nd,hn,dx⟩ := hx
  have rn := am_star_axis w (whole_real w hn)
  have live := aq_live w dx nd nx
  obtain ⟨a,nn,_⟩ := am_total w rn n
  obtain ⟨b,prod,_⟩ := am_total w rn d
  have ny := am_compose w dx xy (am_one_right w (ad_axis w dx))
  exact ⟨a,b,whole_square w hn nn,aq_live w nn live live,
    whole_times_count w hn hd prod,am_compose w nn ny prod⟩

theorem field_rational (w : rw_marked Q e o f M D P) :
    UnitField Q e o x ↔ ZRational Q e o x := by
  constructor
  · intro h
    exact h _ (zr_whole w (.inl (rc_null am_refl))) (zr_whole w (.inl (count_one w)))
      (fun _ _ _ => zr_add w) (fun _ _ => zr_neg w)
      (fun _ _ _ => zr_mul w) (fun _ _ => count_reciprocal w)
  rintro ⟨d,n,hd,nd,hn,dx⟩ S so se add neg mul inv
  have signed : ∀ a, Whole Q e o a → S a :=
    fun _ ha => whole_action w S so add neg se ha am_one_left
  have rd := ad_axis w dx
  obtain ⟨v,vd⟩ := ap_divide w rd am_unit nd
  obtain ⟨u,vn,_⟩ := am_total w (ad_axis w vd) n
  have vx := am_move w vn am_refl am_refl (am_rev (am_assoc w vd dx am_one_left vn))
  exact mul v n x (inv d v (signed d (.inl hd)) nd (aq_comm w vd rd)) (signed n hn) vx

/-- Every requested reciprocal exists, with one value up to rows. -/
theorem field_inverse (w : rw_marked Q e o f M D P)
    (hx : UnitField Q e o x) (nx : ¬ SameRow Q x o) :
    ∃ y, UnitField Q e o y ∧ am_mul Q e o x y e ∧
      ∀ z, am_mul Q e o x z e → SameRow Q y z := by
  have rx := (field_rational w).mp hx
  obtain ⟨y,yx⟩ := ap_divide w (zr_axis w rx) am_unit nx
  have xy := am_reverse w yx
  exact ⟨y,(field_rational w).mpr (count_reciprocal w rx nx xy),xy,
    fun _ xz => (am_cancel w nx xy xz).mpr am_refl⟩

/-- Start at zero and allow only unit steps whose endpoints are in F.
    Leastness is expressed by ranging over predicates of rows. -/
def UnitSteps (Q : X → X → Prop) (e o : X) (F : X → Prop) (x : X) : Prop :=
  ∀ S : X → Prop, (∀ a, F a → SameRow Q a o → S a) →
    (∀ a b, F a → F b → S a → IntrinsicSum Q a e b → S b) → S x

theorem steps_inside {F : X → Prop}
    (contains : ∀ a, rc_count Q e o a → F a) :
    UnitSteps Q e o F x ↔ rc_count Q e o x := by
  constructor
  · exact fun hx S zero step =>
      hx S (fun a _ => zero a) (fun a b _ _ => step a b)
  intro hx S zero step
  exact rc_induct hx S (fun a h => zero a (contains a (rc_null h)) h)
    (fun a b ha sa ab => step a b (contains a ha) (contains b (rc_succ ha ab)) sa ab)

theorem field_steps (w : rw_marked Q e o f M D P) :
    UnitSteps Q e o (UnitField Q e o) x ↔ rc_count Q e o x :=
  steps_inside (fun _ ha => (field_rational w).mpr (zr_whole w (.inl ha)))

#print axioms UnitField
#print axioms count_reciprocal
#print axioms field_rational
#print axioms field_inverse
#print axioms UnitSteps
#print axioms steps_inside
#print axioms field_steps
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
