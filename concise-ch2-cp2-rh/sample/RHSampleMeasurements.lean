import RHSampleClosure

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}


/-- The selected pair records the symmetric algebraic measurements.
    The input here includes the archived axis naming convention, so
    numerical outputs are unique as point names. -/
theorem sample_measurements (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ k t x, T k t → ∃ v, Contact.A T k v ∧ Contact.Agree T k x v ∧ (T k x → T v k)) ∧
    (∀ k y t s, T k t → T y s → (¬ ∃ i, T k i ∧ T y i) →
      ∃ a, ContactPath T a k y a ∧ KeepsShared T a k) ∧
    (∀ a b x u w z, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a x u → ContactPath T e b u e →
      ContactPath T e b x w → ContactPath T e a w z → T z e) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) :
    hs_member (PathCompact Q e) (PathPartner Q e)
    (∃ o, Origin Q o ∧ ∀ (sign : Bool) (x y : X),
      (sign = false → rball Q e o x ∧ rball Q e o y) →
    ∃ q t g c s,
      (∀ u v, hs_read Q e o sign e x e y u v ↔ u = q ∧ v = t) ∧
      (∀ u v, hs_read Q e o sign e y e x u v ↔ u = q ∧ v = t) ∧
      IntrinsicSum Q q t e ∧
      (∀ b, hs_sign Q o sign q b ↔ b = g) ∧
      (∀ b, ro_real_square Q e o b ∧ am_mul Q e o b b t ↔ b = c) ∧
      (∀ b, ro_real_square Q e o b ∧ am_mul Q e o b b g ↔ b = s) ∧
      (s = o ↔ SameRow Q x y) ∧ (t = e ↔ SameRow Q x y) ∧
      (c = o ↔ hs_pair Q e o sign e x e y o)) := by
  have s := (sample_select h).1
  obtain ⟨_,_,_,pin⟩ := sample_marked.mpr h
  obtain ⟨o,_,_,_,_,w,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact (hs_member_rule s _).mp ⟨o,ra_origin w,probe_metric_pairs w pin⟩


/-- The selected pair records the radial product, including the
    product of the actual partner amplitudes. -/
theorem sample_depth (h : let T := PathLevel Q e
    (Q e e ∨ ∀ x y, Q x y ↔ PathOpposite T e x y) ∧
    (∀ x y, Contact.A T e x → Contact.Row T y x → y=x) ∧
    T e e ∧ (∃ x y, T x y ∧ ¬ T x x) ∧
    (∀ k t x, T k t → ∃ v, Contact.A T k v ∧ Contact.Agree T k x v ∧ (T k x → T v k)) ∧
    (∀ k y t s, T k t → T y s → (¬ ∃ i, T k i ∧ T y i) →
      ∃ a, ContactPath T a k y a ∧ KeepsShared T a k) ∧
    (∀ a b x u w z, ContactPath T e a e a → ContactPath T e b e b →
      ContactPath T e a x u → ContactPath T e b u e →
      ContactPath T e b x w → ContactPath T e a w z → T z e) ∧
    (∀ x y, ∃ k t, T k t ∧ Contact.Agree T k x y) ∧
    ∀ f d, (∀ t, Contact.A T e t → ¬ T f t) → T d e → T d f →
    ∀ k a b z u v, T k e → CrossReading T e f k a b z →
      CrossReading T e f d e a u → (CrossReading T e f k u b v ↔ CrossReading T e f d e z v)) :
    hs_member (PathCompact Q e) (PathPartner Q e)
    (∃ o, Origin Q o ∧
    let H := fun i j => hs_pair Q e o false e i e j
    rball Q e o o ∧ Amplitude Q e o H o o e ∧
    (∀ x, rball Q e o x →
      ∃ c, (∀ a, Amplitude Q e o H x o a ↔ a = c) ∧ ro_positive Q e o c ∧
        (∃ q t, hs_read Q e o false e x e o q t ∧ am_mul Q e o c c t) ∧
        (c = e ↔ SameRow Q x o) ∧
        (∀ b, am_mul Q e o e c b ↔ b = c) ∧ (∀ b, am_mul Q e o c e b ↔ b = c)) ∧
    (∀ a b c i j u v, ro_positive Q e o c → am_mul Q e o a b i → am_mul Q e o b c j →
      am_mul Q e o i c u → am_mul Q e o a j v → u = v) ∧
    ∀ x y c d, rball Q e o x → rball Q e o y →
      Amplitude Q e o H x o c → Amplitude Q e o H y o d →
      ∃ z k, rball Q e o z ∧ Amplitude Q e o H z o k ∧
        (∀ b, am_mul Q e o c d b ↔ b = k) ∧
        ∃ a b g p q r, hs_cube Q e o c a ∧ hs_cube Q e o d b ∧ hs_cube Q e o k g ∧
          am_mul Q e o a b g ∧ am_mul Q e o a p e ∧ am_mul Q e o b q e ∧ am_mul Q e o g r e ∧
          (∀ u, Amplitude Q e o (PathPartner Q e) x o u ↔ u = p) ∧ (∀ u, Amplitude Q e o (PathPartner Q e) y o u ↔ u = q) ∧
          (∀ u, Amplitude Q e o (PathPartner Q e) z o u ↔ u = r) ∧ am_mul Q e o p q r) := by
  have s := (sample_select h).1
  obtain ⟨_,_,_,pin⟩ := sample_marked.mpr h
  obtain ⟨o,_,_,_,_,w,k',l'⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact (hs_member_rule s _).mp ⟨o,ra_origin w,live_depth_laws w pin k' l'⟩

#print axioms sample_measurements
#print axioms sample_depth
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
