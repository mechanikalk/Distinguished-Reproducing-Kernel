import RHComposite

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X Y : Type} {Q M D P : X → X → Prop}
variable {e o f i p q x y m n : X} {R : X → Y → Y → Prop} {init a b : Y}

/-- Each prime step acts on the state through its norm. Every unit
    denotes the empty path. No order on the prime classes is chosen. -/
def NormPath (Q : X → X → Prop) (e o i : X) (R : X → Y → Y → Prop)
    (init : Y) (x : X) (a : Y) : Prop :=
  ∀ A : X → Y → Prop, (∀ u, LatticeUnit Q e o i u → A u init) →
    (∀ p x y n a b, PrimeEquation Q e o i p → A x a → am_mul Q e o p x y →
      NormAt Q e o p n → R n a b → A y b) → A x a

theorem norm_path_base (hu : LatticeUnit Q e o i x) : NormPath Q e o i R init x init :=
  fun _ start _ => start x hu

theorem norm_path_step (hp : PrimeEquation Q e o i p) (prev : NormPath Q e o i R init x a)
    (px : am_mul Q e o p x y) (pn : NormAt Q e o p n) (step : R n a b) :
    NormPath Q e o i R init y b :=
  fun A start grow => grow p x y n a b hp (prev A start grow) px pn step

theorem norm_path_info (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : NormPath Q e o i R init x a) :
    Gaussian Q e o i x ∧ ¬ SameRow Q x o ∧ (LatticeUnit Q e o i x → init = a) := by
  refine path (fun y b => Gaussian Q e o i y ∧ ¬ SameRow Q y o ∧
    (LatticeUnit Q e o i y → init = b)) ?_ ?_
  · intro u hu
    obtain ⟨_,_,uv⟩ := hu.2
    exact ⟨hu.1,fun h => am_one_live w ((am_zero w uv).mpr (.inl h)),fun _ => rfl⟩
  intro p d _ _ _ _ hp ih pd _ _
  exact ⟨gaussian_mul w hi hp.1 ih.1 pd,fun h => ((am_zero w pd).mp h).elim hp.2.1 ih.2.1,
    fun unit => (prime_misses_unit w hi hp unit ⟨d,ih.1,pd⟩).elim⟩

theorem norm_path_invariant (w : rw_marked Q e o f M D P) (I : Y → Prop) (base : I init)
    (closed : ∀ n a b, Aligned Q e n → I a → R n a b → I b)
    (path : NormPath Q e o i R init x a) : I a :=
  path (fun _ b => I b) (fun _ _ => base)
    (fun _ _ _ n u v _ ih _ pn step => closed n u v (norm_aligned w pn) ih step)

/-- Existence requires totality on invariant states, independently of
    whether the updates commute. -/
theorem norm_path_total (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (I : Y → Prop) (base : I init)
    (closed : ∀ n a b, Aligned Q e n → I a → R n a b → I b)
    (total : ∀ n a, Aligned Q e n → I a → ∃ b, R n a b)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o) :
    ∃ a, NormPath Q e o i R init x a := by
  refine prime_induction w pin hi hx nx (fun y => ∃ a, NormPath Q e o i R init y a)
    (fun _ hu => ⟨init,norm_path_base hu⟩) ?_
  rintro p _ _ hp _ _ ⟨u,path⟩ px
  obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
  obtain ⟨v,step⟩ := total n u (norm_aligned w pn) (norm_path_invariant w I base closed path)
  exact ⟨v,norm_path_step hp path px pn step⟩

/-- Moving a unit to the start leaves every prime update unchanged. -/
theorem norm_path_unit (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (path : NormPath Q e o i R init x a) (xy : Associate Q e o i x y) :
    NormPath Q e o i R init y a := by
  obtain ⟨u,hu,ux⟩ := xy
  refine path (fun d b => ∀ z, am_mul Q e o u d z → NormPath Q e o i R init z b)
    (fun _ hd _ ud => norm_path_base (unit_product w hi hu hd ud)) ?_ y ux
  intro p d _ _ _ _ hp ih pd pn step _ uz
  obtain ⟨t,ud,_⟩ := am_total w (gaussian_axis w hu.1) d
  obtain ⟨_,up,_⟩ := am_total w (gaussian_axis w hu.1) p
  exact norm_path_step hp (ih t ud)
    (az_exchange w up (aq_comm w up (gaussian_axis w hp.1)) pd ud uz) pn step

/-- Move a specified prime occurrence to the last position. If the
    final prime is an associate, it already has the required norm.
    Otherwise the occurrence comes from the prefix and one local
    interchange moves it past the final update. -/
theorem norm_path_strip (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (I : Y → Prop) (base : I init)
    (closed : ∀ n a b, Aligned Q e n → I a → R n a b → I b)
    (swap : ∀ n m a b c, Aligned Q e n → Aligned Q e m → I a →
      R n a b → R m b c → ∃ d, R m a d ∧ R n d c)
    (hq : PrimeEquation Q e o i q) (qm : NormAt Q e o q m)
    (path : NormPath Q e o i R init y b) (hx : Gaussian Q e o i x) (qx : am_mul Q e o q x y) :
    ∃ a, NormPath Q e o i R init x a ∧ R m a b := by
  let Goal (z : X) (v : Y) := NormPath Q e o i R init z v ∧
    ∀ d, Gaussian Q e o i d → am_mul Q e o q d z → ∃ u, NormPath Q e o i R init d u ∧ R m u v
  suffices Goal y b from this.2 x hx qx
  refine path Goal ?_ ?_
  · exact fun _ hu => ⟨norm_path_base hu,fun d hd qd =>
      (prime_misses_unit w hi hq hu ⟨d,hd,qd⟩).elim⟩
  intro p d z n u v hp ih pd pn step
  refine ⟨norm_path_step hp ih.1 pd pn step,?_⟩
  intro t ht qt
  obtain ⟨hd,nd,_⟩ := norm_path_info w hi ih.1
  rcases prime_divides_product w pin hi hq hp.1 hd pd ⟨t,ht,qt⟩ with hit|⟨l,hl,ql⟩
  · have qp := (prime_match w hi hq hp).mp hit
    have nz : ¬ SameRow Q z o := fun h => ((am_zero w pd).mp h).elim hp.2.1 nd
    have dt := associate_back w ((cofactor_class w nz hd ht pd qt).mp qp)
    have eq : ∀ r, Gaussian Q e o i r ↔ Gaussian Q e o i r := fun _ => Iff.rfl
    have qn := image_norm w pin hi eq hp.1 hp.2.1 ((same_image_iff w pin hi eq hp.1 hp.2.1).mpr qp) pn
    have same : n = m := pin (rw_exact pin (norm_aligned w qm)) (norm_unique w qn qm)
    exact ⟨u,norm_path_unit w hi ih.1 dt,same ▸ step⟩
  obtain ⟨r,prev,first⟩ := ih.2 l hl ql
  obtain ⟨s,ls,sv⟩ := swap m n r u v (norm_aligned w qm) (norm_aligned w pn)
    (norm_path_invariant w I base closed prev) first step
  obtain ⟨j,pl,_⟩ := am_total w (gaussian_axis w hp.1) l
  obtain ⟨_,pq,_⟩ := am_total w (gaussian_axis w hp.1) q
  have qj := az_exchange w pq (aq_comm w pq (gaussian_axis w hq.1)) ql pl pd
  have jt : j = t := pin (rw_exact pin (gaussian_axis w ht)) ((am_cancel w hq.2.1 qj qt).mpr am_refl)
  exact ⟨s,jt ▸ norm_path_step hp prev pl pn ls,sv⟩

/-- Local determinism and interchange on invariant states give one
    result on the entire denominator image, including repeated primes. -/
theorem norm_path_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (I : Y → Prop) (base : I init)
    (closed : ∀ n a b, Aligned Q e n → I a → R n a b → I b)
    (single : ∀ n a b c, Aligned Q e n → I a → R n a b → R n a c → b = c)
    (swap : ∀ n m a b c, Aligned Q e n → Aligned Q e m → I a →
      R n a b → R m b c → ∃ d, R m a d ∧ R n d c)
    (left : NormPath Q e o i R init x a) (right : NormPath Q e o i R init y b)
    (xy : Associate Q e o i x y) : a = b := by
  let Goal (d : X) (u : Y) := NormPath Q e o i R init d u ∧
    ∀ v, NormPath Q e o i R init d v → u = v
  suffices Goal x a from this.2 b (norm_path_unit w hi right (associate_back w xy))
  refine left Goal ?_ ?_
  · exact fun _ hu => ⟨norm_path_base hu,fun _ other => (norm_path_info w hi other).2.2 hu⟩
  intro p d _ n u v hp ih pd pn step
  refine ⟨norm_path_step hp ih.1 pd pn step,?_⟩
  intro t other
  obtain ⟨r,prev,final⟩ := norm_path_strip w pin hi I base closed swap hp pn other
    (norm_path_info w hi ih.1).1 pd
  have same := ih.2 r prev
  subst r
  exact single n u v t (norm_aligned w pn) (norm_path_invariant w I base closed ih.1) step final

#print axioms NormPath
#print axioms norm_path_base
#print axioms norm_path_step
#print axioms norm_path_info
#print axioms norm_path_invariant
#print axioms norm_path_total
#print axioms norm_path_unit
#print axioms norm_path_strip
#print axioms norm_path_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
