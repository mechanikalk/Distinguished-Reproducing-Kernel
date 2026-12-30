import RHSpectralCount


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
variable {A B C U V W : X × X} {R S T Z : X × X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {N : ι → ι → X} {u₁ u₂ u₃ u₄ : ι → X}

variable {κ : Type} {J : κ → Prop} {G : (κ → X → Prop) → X → Prop}
variable {F : κ → ι → X} {vals : κ → X} {α β γ δ : κ}

/-- The order test for an eigenvalue comes from the internal trichotomy
    on self-adjoint scalars. -/
theorem spectral_decide (w : rw_marked Q e o f M D P) (real : am_star Q e o x x) :
    (ro_positive Q e o x ∨ ¬ ro_positive Q e o x) ∧
    ((∃ p, ro_positive Q e o p ∧ IntrinsicSum Q x p o) ∨
      ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q x p o)) := by
  have nonneg (s : ro_real_square Q e o x) :
      ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q x p o) := by
    rintro ⟨p,h,op⟩
    exact h.2 (ro_proper w s h.1 op).2
  rcases ro_trichotomy w real with z|p|n
  · exact ⟨.inr (fun pos => pos.2 z),.inr (nonneg (ro_transport w ro_zero (am_rev z)))⟩
  · exact ⟨.inl p,.inr (nonneg p.1)⟩
  exact ⟨.inr (fun pos => nonneg pos.1 n),.inl n⟩

theorem spectral_count_one (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (enum : IndexSum Q o J G)
    (family : ∀ i, J i → GramEigen Q e o false I H Y (vals i) (F i))
    (orth : ∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) :
    (∀ i, J i → ¬ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o)) ∨
    ∃ a, (J a ∧ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals a) p o)) ∧
      ∀ i, J i → (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o) → a = i := by
  refine spectral_cover_one (S:=fun i => ∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o) enum ?_ ?_
  · intro i hi
    exact (spectral_decide w (spectral_eigen w sum ry (family i hi)).1).2
  intro a b ha hb nab
  refine spectral_one (J:=fun i => J i ∧ (∃ p, ro_positive Q e o p ∧ IntrinsicSum Q (vals i) p o)) (F:=F) w sum ry
    (fun i h => (family i h.1).1)
    (fun i j h g ne => spectral_vanish w sum (family i h.1) (orth i j h.1 g.1 ne))
    ?_ ha hb nab
  intro i h
  obtain ⟨_,_,t,_,pos,m,mix⟩ := spectral_eigen w sum ry (family i h.1)
  obtain ⟨_,p,op⟩ := h.2
  exact ⟨t,mix,spectral_opposed w op p pos m⟩

theorem spectral_count_two (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (enum : IndexSum Q o J G)
    (family : ∀ i, J i → GramEigen Q e o false I H Y (vals i) (F i))
    (orth : ∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) :
    (∀ i, J i → ¬ (ro_positive Q e o (vals i))) ∨
    ∃ a b, (J a ∧ (ro_positive Q e o (vals a))) ∧ (J b ∧ (ro_positive Q e o (vals b))) ∧
      ∀ i, J i → (ro_positive Q e o (vals i)) → a = i ∨ b = i := by
  refine spectral_cover_two (S:=fun i => ro_positive Q e o (vals i)) enum ?_ ?_
  · intro i hi
    exact (spectral_decide w (spectral_eigen w sum ry (family i hi)).1).1
  intro a b c ha hb hc nab nac nbc
  refine spectral_two (J:=fun i => J i ∧ (ro_positive Q e o (vals i))) (F:=F) w sum ry
    (fun i h => (family i h.1).1)
    (fun i j h g ne => spectral_vanish w sum (family i h.1) (orth i j h.1 g.1 ne))
    ?_ ha hb hc nab nac nbc
  intro i h
  obtain ⟨_,_,t,_,pos,m,mix⟩ := spectral_eigen w sum ry (family i h.1)
  exact ⟨t,mix,spectral_strict w h.2 pos m⟩

theorem spectral_count_three (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (enum : IndexSum Q o J G)
    (family : ∀ i, J i → GramEigen Q e o sign I H Y (vals i) (F i))
    (orth : ∀ i j, J i → J j → i ≠ j → IndexPair Q e o H (F i) (F j) o) :
    (∀ i, J i → ¬ (¬ SameRow Q (vals i) o)) ∨
    ∃ a b c, (J a ∧ (¬ SameRow Q (vals a) o)) ∧ (J b ∧ (¬ SameRow Q (vals b) o)) ∧ (J c ∧ (¬ SameRow Q (vals c) o)) ∧
      ∀ i, J i → (¬ SameRow Q (vals i) o) → a = i ∨ b = i ∨ c = i := by
  refine spectral_cover_three (S:=fun i => ¬ SameRow Q (vals i) o) enum ?_ ?_
  · intro i hi
    rcases hs_row_cases w (vals i) o with z|live
    · exact .inr (fun neg => neg z)
    exact .inl live
  intro a b c d ha hb hc hd nab nac nad nbc nbd ncd
  refine spectral_three (J:=fun i => J i ∧ (¬ SameRow Q (vals i) o)) (F:=F) (sign:=sign) w sum ry
    (fun i h => (family i h.1).1)
    (fun i j h g ne => spectral_vanish w sum (family i h.1) (orth i j h.1 g.1 ne))
    ?_ ha hb hc hd nab nac nad nbc nbd ncd
  intro i h
  obtain ⟨_,_,t,_,pos,m,mix⟩ := spectral_eigen w sum ry (family i h.1)
  exact ⟨t,mix,fun z => pos.2 (((am_zero w m).mp z).resolve_left h.2)⟩

#print axioms spectral_decide
#print axioms spectral_count_one
#print axioms spectral_count_two
#print axioms spectral_count_three
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
