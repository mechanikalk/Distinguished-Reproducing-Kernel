import RHClearing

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

variable {A B C E H : X → X → Prop} {S T : X → Prop}

/-- Among paired motions, precisely the symmetries of the walk that do
    not return the mark in two steps pass the interchange test. -/
theorem root_stabilizer (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z) (pair : pmv_pair Q A B) :
    RootMotion Q e A ↔
      (Inside (Moved S A) S ∧ Inside S (Moved S A)) ∧ ¬ (∃ a, A e a ∧ A a e) := by
  constructor
  · intro h
    obtain ⟨j,hj,ej,_⟩ := root_data w h
    have gj := gaussian_change w hj hi (gaussian_turn w hj)
    have uj := (four_units w hj j).mpr (.inr (.inr (.inl am_refl)))
    refine ⟨(image_full w pin hi eq pair ej).mpr
      ((unit_iff_norm w hi gj).mpr (unit_norm w hj uj)),?_⟩
    rintro ⟨a,ea,ae⟩
    exact ((root_period w h ea ae ea ae).2 (am_one_live w)).2.1 am_refl
  rintro ⟨full,non⟩
  obtain ⟨a,ea⟩ := pair.1.1 e
  obtain ⟨b,ab⟩ := pair.1.1 a
  have aa : am_mul Q e o a a b := am_of (am_exact w pair) ea ab
  have not_one : ¬ am_mul Q e o a a e := by
    intro one
    have be : b = e := pin (.inl rfl) (am_congr w aa one am_refl am_refl)
    subst b
    exact non ⟨a,ea,ab⟩
  refine ⟨B,a,b,pair,ea,ab,(interchange_iff w).mpr ?_⟩
  have unit := (image_full w pin hi eq pair ea).mp full
  rcases (four_units w hi a).mp unit with r|r|r|r
  · exact (not_one (am_move w (am_one_right w am_unit) r r am_refl)).elim
  · exact (not_one ((an_left w r).mpr (an_swap w r))).elim
  · obtain ⟨n,en,ii⟩ := hi
    exact (ag_rows w am_refl (am_congr w ii aa r r) am_refl).mp en
  obtain ⟨n,en,ii⟩ := hi
  have ai := am_reverse w (an_square_inverse w en ii r)
  exact ag_distrib w r ai aa (am_zero_right w (ad_axis w aa))

/-- Every immediate image has an actual inverse point as representative.
    Conversely every such prime point realizes its whole image. -/
theorem image_realization (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z) :
    ImmediateImage Q S T ↔
      ∃ x q, Node Q e o f i x e q ∧ PrimeEquation Q e o i q ∧
        ∀ s, T s ↔ Clears Q e f S x s := by
  constructor
  · intro h
    obtain ⟨A,B,pair,ta,at'⟩ := h.1
    obtain ⟨q,ea⟩ := pair.1.1 e
    have out : ∀ z, T z ↔ Moved S A z := fun z => ⟨@ta z,@at' z⟩
    have prime := (image_prime w pin hi eq pair ea out).mp h
    have atom := (prime_iff_atom w hi).mp prime
    obtain ⟨x,_,_,node,_⟩ := inverse_node w hi atom.1 atom.2.1 atom.2.2.1
    exact ⟨x,q,node,prime,fun s => (out s).trans (clears_image w pin hi eq node pair ea s).symm⟩
  rintro ⟨x,q,node,prime,test⟩
  obtain ⟨A,B,p,ea⟩ := (ra_axis w (gaussian_axis w node.1)).resolve_left node.2.1
  have out := fun s => (test s).trans (clears_image w pin hi eq node (pmv_of p) ea s)
  exact (image_prime w pin hi eq (pmv_of p) ea out).mpr prime

/-- Equality of the observed return sets is exactly equality of the
    denominator classes, even for different points and numerators. -/
theorem point_class (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ z, S z ↔ Gaussian Q e o i z)
    (nx : Node Q e o f i x p q) (ny : Node Q e o f i y r s) :
    (∀ a, Clears Q e f S x a ↔ Clears Q e f S y a) ↔ Associate Q e o i q s := by
  obtain ⟨A,B,pa,ea⟩ := (ra_axis w (gaussian_axis w nx.1)).resolve_left nx.2.1
  obtain ⟨C,E,pc,ec⟩ := (ra_axis w (gaussian_axis w ny.1)).resolve_left ny.2.1
  have ax := clears_image w pin hi eq nx (pmv_of pa) ea
  have cy := clears_image w pin hi eq ny (pmv_of pc) ec
  apply Iff.trans _ (image_associate w pin hi eq (pmv_of pa) ea (pmv_of pc) ec)
  constructor
  · intro both
    exact ⟨fun ⦃a⦄ h => (cy a).mp ((both a).mp ((ax a).mpr h)),
           fun ⦃a⦄ h => (ax a).mp ((both a).mpr ((cy a).mpr h))⟩
  rintro ⟨ac,ca⟩ a
  exact (ax a).trans ((Iff.intro (@ac a) (@ca a)).trans (cy a).symm)

/-- Read the order of images, the root test and prime classes on the
    same reachable set. -/
def ImageLaws (Q : X → X → Prop) (e o f i : X) (S : X → Prop) : Prop :=
  (∀ A B, pmv_pair Q A B →
    (RootMotion Q e A ↔
      (Inside (Moved S A) S ∧ Inside S (Moved S A)) ∧ ¬ (∃ a, A e a ∧ A a e)) ∧
    ∀ a, A e a →
      (Inside (Moved S A) S ↔ S a) ∧
      (Inside (Moved S A) S ∧ Inside S (Moved S A) ↔ LatticeUnit Q e o i a) ∧
      ∀ C E c, pmv_pair Q C E → C e c →
        (Inside (Moved S A) (Moved S C) ↔ ∃ u, Gaussian Q e o i u ∧ am_mul Q e o c u a)) ∧
  (∀ q, (∃ A B, pmv_pair Q A B ∧ A e q ∧ ImmediateImage Q S (Moved S A)) ↔
    PrimeEquation Q e o i q) ∧
  (∀ T, ImmediateImage Q S T ↔ ∃ x q, Node Q e o f i x e q ∧ PrimeEquation Q e o i q ∧
    ∀ s, T s ↔ Clears Q e f S x s) ∧
  (∀ x p q, Node Q e o f i x p q →
    (∀ s, Clears Q e f S x s ↔ ∃ u, Gaussian Q e o i u ∧ am_mul Q e o q u s) ∧
    (ImmediateImage Q S (Clears Q e f S x) ↔ PrimeEquation Q e o i q) ∧
    ∀ y r s, Node Q e o f i y r s →
      ((∀ a, Clears Q e f S x a ↔ Clears Q e f S y a) ↔ Associate Q e o i q s)) ∧
  ∃ x q, IntrinsicSum Q e i q ∧ Node Q e o f i x e q ∧ ImmediateImage Q S (Clears Q e f S x)

theorem walk_images (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H) :
    ImageLaws Q e o f i (Walk M H o) := by
  obtain ⟨j,hj,ej,_⟩ := root_data w h
  have eq : ∀ z, Walk M H o z ↔ Gaussian Q e o i z := fun _ =>
    (walk_lattice w pin h hj ej).trans ⟨gaussian_change w hj hi,gaussian_change w hi hj⟩
  refine ⟨?_,fun _ => prime_motion w pin hi eq,fun _ => image_realization w pin hi eq,?_,?_⟩
  · intro A B pair
    exact ⟨root_stabilizer w pin hi eq pair,fun _ ea =>
      ⟨image_inside w hi eq pair ea,image_full w pin hi eq pair ea,
       fun _ _ _ => image_order w pin hi eq pair ea⟩⟩
  · intro x p q node
    exact ⟨fun _ => clears_iff w hi eq node,point_prime w pin hi eq node,
      fun _ _ _ => point_class w pin hi eq node⟩
  obtain ⟨q,_,ei,_,_,atom⟩ := first_atom w hi
  obtain ⟨x,_,_,node,_⟩ := inverse_node w hi atom.1 atom.2.1 atom.2.2.1
  exact ⟨x,q,ei,node,(point_prime w pin hi eq node).mpr ((prime_iff_atom w hi).mpr atom)⟩

#print axioms root_stabilizer
#print axioms image_realization
#print axioms point_class
#print axioms walk_images
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
