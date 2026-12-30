import RHBounds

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

/-- A test at each count either supplies the common goal G or certifies
    the local property R. Induction retains all previous certificates. -/
theorem count_scan (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (G : Prop) (R : X → Prop)
    (test : ∀ x, rc_count Q e o x → G ∨ R x) :
    G ∨ ∀ x, rc_count Q e o x → Within Q e o x n → R x := by
  refine rc_induct hn (fun a => G ∨ ∀ x, rc_count Q e o x → Within Q e o x a → R x) ?_ ?_
  · intro a ao
    have ha : rc_count Q e o a := rc_null ao
    rcases test a ha with done'|ok
    · exact .inl done'
    right
    rintro x hx ⟨v,hv,xv⟩
    have xo := (ro_proper w (roc_nonnegative w hx) (roc_nonnegative w hv)
      ((ag_rows w am_refl am_refl ao).mp xv)).1
    have xa : x = a := pin (rw_exact pin (am_star_axis w (rc_self w ha)))
      (am_trans xo (am_rev ao))
    subst x
    exact ok
  intro a b ha ih ab
  rcases ih with done'|prev
  · exact .inl done'
  have hb := rc_succ ha ab
  rcases test b hb with done'|ok
  · exact .inl done'
  right
  rintro x hx ⟨v,hv,xv⟩
  rcases rc_cases hv with vo|⟨c,hc,cv⟩
  · have xb : x = b := pin (rw_exact pin (am_star_axis w (rc_self w hb)))
      ((rc_add_zero w vo).mp xv)
    subst x
    exact ok
  obtain ⟨t,xc⟩ := (an_group w).reversible.toProbeSum.total x c
  have ta := rc_injective w ((rc_add_step w cv xc).mp xv) ab am_refl
  exact prev x hx ⟨c,hc,(ag_rows w am_refl am_refl ta).mp xc⟩

/-- Check both signs of each magnitude in the count interval. -/
theorem box_scan (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hn : rc_count Q e o n) (G : Prop) (R : X → Prop)
    (test : ∀ x, Whole Q e o x → G ∨ R x) :
    G ∨ ∀ x, Box Q e o x n → R x := by
  let Both (a : X) := ∀ x, SameRow Q x a ∨ IntrinsicSum Q a x o → R x
  have check : ∀ a, rc_count Q e o a → G ∨ Both a := by
    intro a ha
    rcases test a (.inl ha) with done'|pos
    · exact .inl done'
    obtain ⟨b,ab,_⟩ := (an_group w).inverse a
    have hb : Whole Q e o b := .inr ⟨a,ha,ab⟩
    rcases test b hb with done'|neg
    · exact .inl done'
    right
    rintro x (xa|ax)
    · have eq : x = a := pin (rw_exact pin (am_star_axis w (rc_self w ha))) xa
      subst x
      exact pos
    have eq : x = b := pin (rw_exact pin (am_star_axis w (whole_real w hb))) (an_unique w ax ab)
    subst x
    exact neg
  rcases count_scan w pin hn G Both check with done'|all
  · exact .inl done'
  right
  rintro x ⟨a,ha,bound,sign⟩
  exact all a ha bound x sign

/-- A two-coordinate search. When no witness is found, every point of
    the bounded square is excluded, including both endpoints on each axis. -/
theorem grid_search (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hn : rc_count Q e o n) (S : X → Prop)
    (test : ∀ x, Gaussian Q e o i x → S x ∨ ¬ S x) :
    (∃ x, Gaussian Q e o i x ∧ S x) ∨ ∀ x, Grid Q e o i x n → ¬ S x := by
  let Found := ∃ x, Gaussian Q e o i x ∧ S x
  let Miss (a b : X) := ∀ u z, am_mul Q e o i b u → IntrinsicSum Q a u z → ¬ S z
  have cell : ∀ a, Whole Q e o a → ∀ b, Whole Q e o b → Found ∨ Miss a b := by
    intro a ha b hb
    obtain ⟨u,ib,_⟩ := am_total w (turn_axis w hi) b
    obtain ⟨z,au⟩ := (an_group w).reversible.toProbeSum.total a u
    have hz : Gaussian Q e o i z := ⟨a,b,u,ha,hb,ib,au⟩
    rcases test z hz with yes|no
    · exact .inl ⟨z,hz,yes⟩
    right
    intro v t iv av
    have vu := am_congr w iv ib am_refl am_refl
    have tz := (an_group w).single ((ag_rows w am_refl vu am_refl).mp av) au
    have eq : t = z := pin (rw_exact pin (gaussian_axis w hz)) tz
    subst t
    exact no
  let Row (a : X) := ∀ b, Box Q e o b n → Miss a b
  have row : ∀ a, Whole Q e o a → Found ∨ Row a :=
    fun a ha => box_scan w pin hn Found (Miss a) (cell a ha)
  rcases box_scan w pin hn Found Row row with done'|all
  · exact .inl done'
  right
  rintro z ⟨a,b,u,ha,hb,ib,au⟩
  exact all a ha b hb u z ib au

#print axioms count_scan
#print axioms box_scan
#print axioms grid_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
