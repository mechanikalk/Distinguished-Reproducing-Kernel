import RHGrade

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c i m n p t x y z : X}

/-- Transport a product to any representatives of its three conjugates. -/
theorem mul_star (w : rw_marked Q e o f M D P) (ab : am_mul Q e o a b c)
    (ax : am_star Q e o a x) (by' : am_star Q e o b y) (cz : am_star Q e o c z) :
    am_mul Q e o x y z := by
  obtain ⟨_,xy,_⟩ := am_total w (am_star_axis w (am_star_rev w ax)) y
  exact am_move w xy am_refl am_refl
    (am_star_congr w (ac_star_product w ax by' ab xy) cz am_refl)

theorem divides_star (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (d : Divides Q e o i p x) (pt : am_star Q e o p t) (xy : am_star Q e o x y) :
    Divides Q e o i t y := by
  obtain ⟨u,hu,pu⟩ := d
  obtain ⟨v,_,uv,_,_⟩ := am_star_total w (gaussian_axis w hu)
  exact ⟨v,gaussian_star w hi hu uv,mul_star w pu pt uv xy⟩

theorem unit_star (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hu : LatticeUnit Q e o i x) (xy : am_star Q e o x y) : LatticeUnit Q e o i y :=
  ⟨gaussian_star w hi hu.1 xy,divides_star w hi hu.2 xy am_star_one⟩

/-- Conjugate a candidate factorisation back to the original atom. -/
theorem prime_star (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pt : am_star Q e o p t) :
    PrimeEquation Q e o i t := by
  have h := (prime_iff_atom w hi).mp hp
  have tp := am_star_rev w pt
  refine (prime_iff_atom w hi).mpr ⟨gaussian_star w hi h.1 pt,
    fun ht => h.2.1 (am_star_congr w tp am_star_zero ht),
    fun ht => h.2.2.1 (unit_star w hi ht tp),?_⟩
  intro a b ha hb ab
  obtain ⟨u,_,au,ua,_⟩ := am_star_total w (gaussian_axis w ha)
  obtain ⟨v,_,bv,vb,_⟩ := am_star_total w (gaussian_axis w hb)
  rcases h.2.2.2 u v (gaussian_star w hi ha au) (gaussian_star w hi hb bv)
      (mul_star w ab au bv tp) with hu|hv
  · exact .inl (unit_star w hi hu ua)
  exact .inr (unit_star w hi hv vb)

/-- Conjugating both the divisor and the input preserves the exact count. -/
theorem order_star (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (h : OrderAt Q e o i p x n) (pt : am_star Q e o p t) (xy : am_star Q e o x y) :
    OrderAt Q e o i t y n := by
  let S (u r : X) := Aligned Q e u ∧ ∀ v, am_star Q e o u v → OrderAt Q e o i t v r
  suffices S x n from this.2 y xy
  refine h S ?_ ?_
  · intro u hu miss
    refine ⟨gaussian_axis w hu,fun v uv => order_start (gaussian_star w hi hu uv) ?_⟩
    exact fun d => miss (divides_star w hi d (am_star_rev w pt) (am_star_rev w uv))
  intro u m z r ih pu inc
  refine ⟨am_closed w pu ih.1,?_⟩
  intro a za
  obtain ⟨v,_,uv,_,_⟩ := am_star_total w ih.1
  exact order_step (ih.2 v uv) (mul_star w pu pt uv za) inc

/-- Conjugate each prime step without changing the count on the scalar axis. -/
theorem grade_star (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (g : Grade Q e o i x n) (xy : am_star Q e o x y) : Grade Q e o i y n := by
  let S (u r : X) := Aligned Q e u ∧ ∀ v, am_star Q e o u v → Grade Q e o i v r
  suffices S x n from this.2 y xy
  refine g S (fun _ hu =>
    ⟨gaussian_axis w hu.1,fun _ uv => grade_base (unit_star w hi hu uv)⟩) ?_
  intro p u m z r hp ih pu inc
  refine ⟨am_closed w pu ih.1,?_⟩
  intro a za
  obtain ⟨_,_,pt,_,_⟩ := am_star_total w (gaussian_axis w hp.1)
  obtain ⟨v,_,uv,_,_⟩ := am_star_total w ih.1
  exact grade_step (prime_star w hi hp pt) (ih.2 v uv) (mul_star w pu pt uv za) inc

#print axioms mul_star
#print axioms divides_star
#print axioms unit_star
#print axioms prime_star
#print axioms order_star
#print axioms grade_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
