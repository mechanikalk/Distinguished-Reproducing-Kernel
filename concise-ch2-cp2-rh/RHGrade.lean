import RHUnique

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

/-- Total number of prime steps, including repeated factors. A unit
    starts at the origin. This is a relation on the original carrier. -/
def Grade (Q : X → X → Prop) (e o i z n : X) : Prop :=
  ∀ S : X → X → Prop, (∀ u, LatticeUnit Q e o i u → S u o) →
    (∀ p x m y r, PrimeEquation Q e o i p → S x m → am_mul Q e o p x y →
      IntrinsicSum Q m e r → S y r) → S z n

theorem grade_base (hu : LatticeUnit Q e o i u) : Grade Q e o i u o :=
  fun _ start _ => start u hu

theorem grade_step (hp : PrimeEquation Q e o i p) (g : Grade Q e o i x m)
    (px : am_mul Q e o p x y) (inc : IntrinsicSum Q m e n) : Grade Q e o i y n :=
  fun S start step => step p x m y n hp (g S start step) px inc

theorem grade_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hz : Gaussian Q e o i z) (nz : ¬ SameRow Q z o) :
    ∃ n, Grade Q e o i z n := by
  refine prime_induction w pin hi hz nz (fun y => ∃ m, Grade Q e o i y m)
    (fun _ hu => ⟨o,grade_base hu⟩) ?_
  rintro p x y hp _ _ ⟨m,g⟩ px
  obtain ⟨n,inc⟩ := (an_group w).reversible.toProbeSum.total m e
  exact ⟨n,grade_step hp g px inc⟩

theorem grade_info (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (g : Grade Q e o i z n) : Gaussian Q e o i z ∧ ¬ SameRow Q z o ∧ rc_count Q e o n := by
  refine g (fun y m => Gaussian Q e o i y ∧ ¬ SameRow Q y o ∧ rc_count Q e o m) ?_ ?_
  · intro u hu
    obtain ⟨_,_,uv⟩ := hu.2
    exact ⟨hu.1,fun h => am_one_live w ((am_zero w uv).mpr (.inl h)),rc_null am_refl⟩
  exact fun _ _ _ _ _ hp ih px inc =>
    ⟨gaussian_mul w hi hp.1 ih.1 px,fun h => ((am_zero w px).mp h).elim hp.2.1 ih.2.1,
      rc_succ ih.2.2 inc⟩

theorem grade_unit (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (g : Grade Q e o i x m) (hu : LatticeUnit Q e o i u) (ux : am_mul Q e o u x y) :
    Grade Q e o i y m := by
  refine g (fun a n => ∀ b, am_mul Q e o u a b → Grade Q e o i b n)
    (fun _ ha _ ua => grade_base (unit_product w hi hu ha ua)) ?_ y ux
  intro p a r b n hp ih pa inc z ub
  obtain ⟨t,ua,_⟩ := am_total w (gaussian_axis w hu.1) a
  obtain ⟨_,up,_⟩ := am_total w (gaussian_axis w hu.1) p
  exact grade_step hp (ih t ua)
    (az_exchange w up (aq_comm w up (gaussian_axis w hp.1)) pa ua ub) inc

/-- Remove any chosen prime, even when a different prime was adjoined last. -/
theorem grade_strip (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hq : PrimeEquation Q e o i q) (g : Grade Q e o i z n)
    (hx : Gaussian Q e o i x) (qx : am_mul Q e o q x z) :
    ∃ m, Grade Q e o i x m ∧ IntrinsicSum Q m e n := by
  let Goal (y r : X) := Grade Q e o i y r ∧ ∀ a, Gaussian Q e o i a →
    am_mul Q e o q a y → ∃ b, Grade Q e o i a b ∧ IntrinsicSum Q b e r
  suffices Goal z n from this.2 x hx qx
  refine g Goal ?_ ?_
  · exact fun u hu => ⟨grade_base hu,fun a ha qa =>
      (prime_misses_unit w hi hq hu ⟨a,ha,qa⟩).elim⟩
  intro p d m y r hp ih pd inc
  refine ⟨grade_step hp ih.1 pd inc,?_⟩
  intro a ha qa
  have hd := (grade_info w hi ih.1).1
  have identify {b : X} (qb : am_mul Q e o q b y) : b = a :=
    pin (rw_exact pin (gaussian_axis w ha)) ((am_cancel w hq.2.1 qb qa).mpr am_refl)
  refine ⟨m,?_,inc⟩
  rcases prime_divides_product w pin hi hq hp.1 hd pd ⟨a,ha,qa⟩ with hit|⟨u,hu,qu⟩
  · obtain ⟨v,hv,vq⟩ := (prime_match w hi hq hp).mp hit
    obtain ⟨t,vd,_⟩ := am_total w (gaussian_axis w hv.1) d
    obtain ⟨_,qt,_⟩ := am_total w (gaussian_axis w hq.1) t
    have qv := aq_comm w vq (gaussian_axis w hq.1)
    have eq := identify (am_move w qt am_refl am_refl (am_rev (am_assoc w qv vd pd qt)))
    exact eq ▸ grade_unit w hi ih.1 hv vd
  obtain ⟨l,gl,step⟩ := ih.2 u hu qu
  obtain ⟨b,pu,_⟩ := am_total w (gaussian_axis w hp.1) u
  obtain ⟨_,pq,_⟩ := am_total w (gaussian_axis w hp.1) q
  have eq := identify (az_exchange w pq (aq_comm w pq (gaussian_axis w hq.1)) qu pu pd)
  exact eq ▸ grade_step hp gl pu step

theorem grade_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (g : Grade Q e o i z m) (h : Grade Q e o i z n) : m = n := by
  let Goal (x r : X) := Gaussian Q e o i x ∧ ∀ s, Grade Q e o i x s → r = s
  suffices Goal z m from this.2 n h
  refine g Goal ?_ ?_
  · intro u hu
    refine ⟨hu.1,?_⟩
    intro s other
    suffices Grade Q e o i u s ∧ (LatticeUnit Q e o i u → o = s) from this.2 hu
    refine other (fun a b => Grade Q e o i a b ∧ (LatticeUnit Q e o i a → o = b))
      (fun _ h' => ⟨grade_base h',fun _ => rfl⟩) ?_
    exact fun p a _ _ _ hp ih pa inc => ⟨grade_step hp ih.1 pa inc,fun unit =>
      (prime_misses_unit w hi hp unit ⟨a,(grade_info w hi ih.1).1,pa⟩).elim⟩
  intro p x a y b hp ih px inc
  refine ⟨gaussian_mul w hi hp.1 ih.1 px,?_⟩
  intro s other
  obtain ⟨r,prev,step⟩ := grade_strip w pin hi hp other ih.1 px
  have ar := ih.2 r prev
  subst r
  exact pin (rw_exact pin (am_star_axis w (rc_self w (grade_info w hi other).2.2)))
    ((an_group w).single inc step)

theorem grade_change (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hj : Turn Q e o j) (g : Grade Q e o i z n) : Grade Q e o j z n :=
  g (Grade Q e o j) (fun _ h => grade_base (unit_change w hi hj h))
    (fun _ _ _ _ _ hp => grade_step (prime_change w hi hj hp))

theorem grade_mul (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (gx : Grade Q e o i x a) (gy : Grade Q e o i y b)
    (xy : am_mul Q e o x y z) (ab : IntrinsicSum Q a b c) : Grade Q e o i z c := by
  let Goal (u r : X) := Grade Q e o i u r ∧ ∀ t s, am_mul Q e o u y t →
    IntrinsicSum Q r b s → Grade Q e o i t s
  suffices Goal x a from this.2 z c xy ab
  refine gx Goal ?_ ?_
  · intro u hu
    refine ⟨grade_base hu,?_⟩
    intro t s uy ob
    have sb : s = b := pin (rw_exact pin (am_star_axis w (rc_self w (grade_info w hi gy).2.2)))
      (am_rev ((rc_add_zero w am_refl).mp (an_swap w ob)))
    subst s
    exact grade_unit w hi gy hu uy
  intro p u r v n hp ih pu inc
  refine ⟨grade_step hp ih.1 pu inc,?_⟩
  intro t s vy nb
  obtain ⟨d,uy,_⟩ := am_total w (gaussian_axis w (grade_info w hi ih.1).1) y
  obtain ⟨_,pd,_⟩ := am_total w (gaussian_axis w hp.1) d
  obtain ⟨l,br⟩ := (an_group w).reversible.toProbeSum.total b r
  exact grade_step hp (ih.2 d l uy (an_swap w br))
    (am_move w pd am_refl am_refl (am_rev (am_assoc w pu uy vy pd)))
    ((rc_add_step w inc br).mp (an_swap w nb))

#print axioms grade_base
#print axioms grade_step
#print axioms grade_total
#print axioms grade_info
#print axioms grade_unit
#print axioms grade_strip
#print axioms grade_unique
#print axioms grade_change
#print axioms grade_mul
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
