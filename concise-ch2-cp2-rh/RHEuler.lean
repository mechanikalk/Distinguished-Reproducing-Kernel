import RHEulerProduct
import RHPrimeParents
import RHNormFibre
import RHNative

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

variable {F G : X → X → Prop} {S : X → Prop} {H : X → X → Prop}

/-- Addition of the counts at each prime, expressed without choosing names. -/
def AddCounts (Q F G : X → X → Prop) (p n : X) : Prop :=
  ∃ a b, F p a ∧ G p b ∧ IntrinsicSum Q a b n

theorem represented_factor (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (rep : Represents Q e o i x F) :
    ∃ A, Factorization Q e o i x A ∧ ∀ q n, F q n ↔ A q n := by
  obtain ⟨A,fac⟩ := factor_exists w pin hi rep.1 rep.2.1
  exact ⟨A,fac,fun q n => (rep.2.2 q n).trans (factor_iff_order w pin hi fac).symm⟩

/-- The index in the expansion by prime counts identifies exactly one
    denominator image. The turns on the two sides may differ. -/
theorem euler_class (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hj : Turn Q e o j) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (rx : Represents Q e o i x F) (ry : Represents Q e o j y G) :
    (∀ q n, F q n ↔ G q n) ↔ SameImage Q e S x y := by
  obtain ⟨A,fa,af⟩ := represented_factor w pin hi rx
  obtain ⟨B,fb,bg⟩ := represented_factor w pin hj ry
  have same := same_image_iff (y := x) w pin hi eq (gaussian_change w hj hi ry.1) ry.2.1
  have classes := (factor_class w pin hi hj fa fb).trans same.symm
  exact ⟨fun h => classes.mp (fun q n => (af q n).symm.trans ((h q n).trans (bg q n))),
    fun h q n => (af q n).trans ((classes.mpr h q n).trans (bg q n).symm)⟩

theorem euler_multiply (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (rx : Represents Q e o i x F) (ry : Represents Q e o i y G)
    (xy : am_mul Q e o x y z) : Represents Q e o i z (AddCounts Q F G) := by
  refine ⟨gaussian_mul w hi rx.1 ry.1 xy,
    fun h => ((am_zero w xy).mp h).elim rx.2.1 ry.2.1,?_⟩
  intro q n
  constructor
  · rintro ⟨a,b,fa,gb,ab⟩
    obtain ⟨hq,va⟩ := (rx.2.2 q a).mp fa
    exact ⟨hq,order_mul w pin hi hq va ((ry.2.2 q b).mp gb).2 xy ab⟩
  rintro ⟨hq,v⟩
  obtain ⟨a,va⟩ := order_total w pin hi hq rx.1 rx.2.1
  obtain ⟨b,vb⟩ := order_total w pin hi hq ry.1 ry.2.1
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have cn := order_unique w pin hi hq (order_mul w pin hi hq va vb xy ab) v
  exact ⟨a,b,(rx.2.2 q a).mpr ⟨hq,va⟩,(ry.2.2 q b).mpr ⟨hq,vb⟩,cn ▸ ab⟩

/-- Two descriptions of the same indices. The first ranges over all
    independent finite choices of counts. The second uses the images
    of the walk. No summation or analytic weights occur here. -/
def EulerLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop) : Prop :=
  (∀ F, EulerData Q e o i F ↔ ∃ x, Represents Q e o i x F) ∧
  (∀ x, (S x ∧ ¬ SameRow Q x o) ↔ ∃ F, Represents Q e o i x F) ∧
  (∀ j, Turn Q e o j → ∀ x y F G, Represents Q e o i x F → Represents Q e o j y G →
    ((∀ q n, F q n ↔ G q n) ↔ SameImage Q e S x y)) ∧
  (∀ x y z F G, Represents Q e o i x F → Represents Q e o i y G → am_mul Q e o x y z →
    Represents Q e o i z (AddCounts Q F G)) ∧
  (∀ F G, EulerData Q e o i F → EulerData Q e o i G → EulerData Q e o i (AddCounts Q F G)) ∧
  (∀ p q n m t, PrimeEquation Q e o i p → PrimeEquation Q e o i q →
    NormAt Q e o p n → NormAt Q e o q m → am_star Q e o p t →
    (n=m ↔ Associate Q e o i q p ∨ Associate Q e o i q t)) ∧
  (∀ x n p t a b k, NormAt Q e o x n → PrimeEquation Q e o i p → am_star Q e o p t →
    OrderAt Q e o i p x a → OrderAt Q e o i t x b → IntrinsicSum Q a b k →
    OrderAt Q e o i p n k) ∧
  (∀ x y n a b, NormAt Q e o x n → NormAt Q e o y n →
    Grade Q e o i x a → Grade Q e o i y b → a=b) ∧
  ∀ p q b, PrimeEquation Q e o i p → PrimeEquation Q e o i q → am_mul Q e o p q b →
    (∀ x, (S x ∧ CoverStep Q e S x b) ↔ SameImage Q e S x p ∨ SameImage Q e S x q) ∧
    ∀ x y, PrimeEquation Q e o i x → PrimeEquation Q e o i y → am_mul Q e o x y b →
      (Associate Q e o i p x ∧ Associate Q e o i q y) ∨
      (Associate Q e o i p y ∧ Associate Q e o i q x)

theorem euler_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (root : RootMotion Q e H) : EulerLaws Q e o i (Walk M H o) := by
  have eq := (number_layers w pin hi root).2.2.1
  refine ⟨fun _ => euler_iff w pin hi,?_,fun _ hj _ _ _ _ => euler_class w pin hi hj eq,
    fun _ _ _ _ _ => euler_multiply w pin hi,?_,
    fun _ _ _ _ _ => prime_norm_fibre w pin hi,fun _ _ _ _ _ _ _ => norm_orders w pin hi,
    fun _ _ _ _ _ => norm_grade w pin hi,fun _ _ _ hp hq pq =>
      ⟨prime_parents w pin hi eq hp hq pq,fun _ _ => prime_parents_norm w pin hi hp hq pq⟩⟩
  · intro x
    constructor
    · rintro ⟨walk,live⟩
      exact ⟨fun q n => PrimeEquation Q e o i q ∧ OrderAt Q e o i q x n,
        (eq x).mp walk,live,fun _ _ => Iff.rfl⟩
    rintro ⟨_,g,live,_⟩
    exact ⟨(eq x).mpr g,live⟩
  intro F G hf hg
  obtain ⟨x,rx⟩ := (euler_iff w pin hi).mp hf
  obtain ⟨y,ry⟩ := (euler_iff w pin hi).mp hg
  obtain ⟨z,xy,_⟩ := am_total w (gaussian_axis w rx.1) y
  exact (euler_iff w pin hi).mpr ⟨z,euler_multiply w pin hi rx ry xy⟩

theorem euler_from_datum (h : Concise.ContactInput.datum Q) :
    ∃ e o f M H K L, Origin Q o ∧ pmx_map Q M ∧ M o e ∧ rw_step Q e f M ∧
      RootMotion Q e H ∧ hs_member K L (hs_shared Q e K L ∧
        ∀ i, Turn Q e o i → EulerLaws Q e o i (Walk M H o)) := by
  obtain ⟨e,K,L,sol,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨H,root⟩ := root_exists w
  exact ⟨e,o,f,M,H,K,L,ra_origin w,w.2.1,w.2.2.1,w.2.2.2.2.2.2.1,root,
    (hs_member_rule sol _).mp ⟨hs_at_pair sol pin,fun _ hi => euler_laws w pin hi root⟩⟩

#print axioms represented_factor
#print axioms euler_class
#print axioms euler_multiply
#print axioms euler_laws
#print axioms euler_from_datum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
