import RHReduce
import RHStrata
import RHNumbers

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

variable {S T : X → Prop} {A B H : X → X → Prop}

/-- A proper paired image T passes the test if each paired motion mapping
    S into itself either maps all of S into T or can enter T only from T. -/
def MotionTest (Q : X → X → Prop) (S T : X → Prop) : Prop :=
  (∃ A B, pmv_pair Q A B ∧ Inside T (Moved S A) ∧ Inside (Moved S A) T) ∧
  StrictPart T S ∧ ∀ C E, pmv_pair Q C E → Inside (Moved S C) S →
    Inside (Moved S C) T ∨ ∀ x y, S x → C x y → T y → T x

/-- The gcd alternative is uniform in the input point of C. -/
theorem motion_forward (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (h : ImmediateImage Q S T) : MotionTest Q S T := by
  obtain ⟨A,B,pair,ta,at'⟩ := h.1
  obtain ⟨q,ea⟩ := pair.1.1 e
  have out : ∀ z, T z ↔ Moved S A z := fun z => ⟨@ta z,@at' z⟩
  have prime := (image_prime w pin hi eq pair ea out).mp h
  refine ⟨h.1,h.2.1,?_⟩
  intro C E other sub
  obtain ⟨c,ec⟩ := other.1.1 e
  have hc := (eq c).mp ((image_inside w hi eq other ec).mp sub)
  rcases prime_alternative w pin hi prime hc with qc|gen
  · have ca := (image_order w pin hi eq other ec pair ea).mpr qc
    exact .inl (fun ⦃_⦄ h => at' (ca h))
  right
  intro x y sx xy ty
  have qy := (image_entry w pin eq pair ea).mp (ta ty)
  have qx := generator_cancel w hi gen ((eq x).mp sx) (am_of (am_exact w other) ec xy) qy
  exact at' ((image_entry w pin eq pair ea).mpr qx)

/-- The same dichotomy excludes every intermediate paired image. -/
theorem motion_back (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (h : MotionTest Q S T) : ImmediateImage Q S T := by
  refine ⟨h.1,h.2.1,?_⟩
  rintro ⟨C,E,other,⟨tc,nct⟩,cs,nsc⟩
  rcases h.2.2 C E other cs with ct|pull
  · exact nct ct
  obtain ⟨A,B,pair,ta,at'⟩ := h.1
  obtain ⟨q,eq'⟩ := pair.1.1 e
  obtain ⟨c,ec⟩ := other.1.1 e
  have tq := at' ⟨e,(eq e).mpr (unit_one w hi).1,eq'⟩
  obtain ⟨x,sx,cx⟩ := tc tq
  have tx := pull x q sx cx tq
  have qx := (image_entry w pin eq pair eq').mp (ta tx)
  have xc := aq_comm w (am_of (am_exact w other) ec cx) (gaussian_axis w ((eq x).mp sx))
  have nx := fun xo => mark_live w pair eq' ((am_zero w xc).mpr (.inl xo))
  have hc := (eq c).mp ((image_inside w hi eq other ec).mp cs)
  have unit := (reverse_factor w nx hc xc).mp qx
  exact nsc ((image_full w pin hi eq other ec).mpr unit).2

theorem motion_test_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z) :
    ImmediateImage Q S T ↔ MotionTest Q S T :=
  ⟨motion_forward w pin hi eq,motion_back w pin hi eq⟩


/-- Division, prime divisibility, and reduction at every ball point
    belong to the same reachable set and both choices of the turn. -/
def EuclideanLaws (Q : X → X → Prop) (e o f i : X) (S : X → Prop) : Prop :=
  (∀ a b, Gaussian Q e o i a → Gaussian Q e o i b → (¬ SameRow Q b o) →
    ∃ q p r n d, Gaussian Q e o i q ∧ am_mul Q e o b q p ∧ IntrinsicSum Q p r a ∧
      Gaussian Q e o i r ∧ NormAt Q e o r n ∧ NormAt Q e o b d ∧
      rc_count Q e o n ∧ rc_count Q e o d ∧ Smaller Q e o n d) ∧
  (∀ a b, Gaussian Q e o i a → Gaussian Q e o i b →
    ∃ d, CommonGenerator Q e o i a b d ∧
      ∀ c, Divides Q e o i c a → Divides Q e o i c b → Divides Q e o i c d) ∧
  (∀ q, PrimeEquation Q e o i q ↔
    Gaussian Q e o i q ∧ (¬ SameRow Q q o) ∧ (¬ LatticeUnit Q e o i q) ∧
    ∀ x y z, Gaussian Q e o i x → Gaussian Q e o i y → am_mul Q e o x y z →
      Divides Q e o i q z → Divides Q e o i q x ∨ Divides Q e o i q y) ∧
  (∀ T, ImmediateImage Q S T ↔ MotionTest Q S T) ∧
  ∀ x, rball Q e o x →
    (∀ s, (¬ SameRow Q s o) → Clears Q e f S x s →
      ∃ p q, Node Q e o f i x p q ∧ Divides Q e o i q s) ∧
    ((∃ s, (¬ SameRow Q s o) ∧ Clears Q e f S x s) ↔ ∃ p q, Node Q e o f i x p q) ∧
    (ImmediateImage Q S (Clears Q e f S x) ↔ ∃ p q, Node Q e o f i x p q ∧ PrimeEquation Q e o i q)

theorem walk_euclidean (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H) :
    EuclideanLaws Q e o f i (Walk M H o) := by
  have eq := (number_layers w pin hi h).2.2.1
  refine ⟨?_,?_,fun _ => prime_product_iff w pin hi,fun _ => motion_test_iff w pin hi eq,?_⟩
  · intro a b ha hb nb
    obtain ⟨d,bd,hd⟩ := gaussian_norm w hi hb
    obtain ⟨q,p,r,n,hq,bq,pr,hr,rn,hn,less⟩ := gaussian_division w hi ha hb nb bd hd
    exact ⟨q,p,r,n,d,hq,bq,pr,hr,rn,bd,hn,hd,less⟩
  · intro a b ha hb
    obtain ⟨d,gen⟩ := euclidean_generator w pin hi ha hb
    exact ⟨d,gen,fun _ => common_greatest w hi gen⟩
  intro x hx
  exact ⟨fun _ => clear_to_node w pin hi eq hx,node_iff_clear w pin hi eq hx,
    prime_point_iff w pin hi eq hx⟩

#print axioms walk_euclidean
#print axioms motion_forward
#print axioms motion_back
#print axioms motion_test_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
