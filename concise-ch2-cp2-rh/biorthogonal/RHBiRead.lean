import RHBiExpand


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
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- Reconstruct both homogeneous components of the same vector. -/
theorem bi_coordinates (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A)
    (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A)
    (hi : I α) (ha : BiDual Q e o sign I Y α A) :
    H (fun i z => ∃ k, BiInverse Q e o sign I Y α i k ∧ am_mul Q e o k (Y i).1 z) A.1 ∧
    H (fun i z => ∃ k, BiInverse Q e o sign I Y α i k ∧ am_mul Q e o k (Y i).2 z) A.2 := by
  have expand := bi_expand w sum ry nr total hi ha.1
  constructor
  · refine index_map sum (expand Prod.fst rfl (fun _ _ _ m => m.1)
      (fun _ _ _ s _ => s) (fun _ _ s _ => s)) ?_
    rintro i _ _ ⟨B,k,b,h,m⟩
    exact ⟨k,⟨A,B,ha,b,h⟩,m⟩
  refine index_map sum (expand Prod.snd rfl (fun _ _ _ m => m.2)
    (fun _ _ _ _ s => s) (fun _ _ _ s => s)) ?_
  rintro i _ _ ⟨B,k,b,h,m⟩
  exact ⟨k,⟨A,B,ha,b,h⟩,m⟩

/-- Evaluate an actual pair of component sums. Coefficients are allowed
    to be given by a relation, with uniqueness only up to row agreement. -/
theorem bi_evaluate (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (single : ∀ i a b, I i → N α i a → N α i b → SameRow Q a b)
    (rb : Aligned Q e B.1)
    (p : H (fun i z => ∃ k, N α i k ∧ am_mul Q e o k (Y i).1 z) A.1)
    (q : H (fun i z => ∃ k, N α i k ∧ am_mul Q e o k (Y i).2 z) A.2)
    (r : H (fun i z => ∃ k c, N α i k ∧ hs_form Q e o sign (Y i) B c ∧ am_mul Q e o k c z) t) :
    hs_form Q e o sign A B t := by
  refine sum (fun J F => (∀ i a b, J i → N α i a → N α i b → SameRow Q a b) →
    ∀ x y t, F (fun i z => ∃ k, N α i k ∧ am_mul Q e o k (Y i).1 z) x →
      F (fun i z => ∃ k, N α i k ∧ am_mul Q e o k (Y i).2 z) y →
      F (fun i z => ∃ k c, N α i k ∧ hs_form Q e o sign (Y i) B c ∧ am_mul Q e o k c z) t →
      hs_form Q e o sign (x,y) B t) ?_ ?_ single A.1 A.2 t p q r
  · intro _ x y t hx hy ht
    cases hx
    cases hy
    cases ht
    obtain ⟨_,bb⟩ := hs_total w sign rb rb B.2 B.2
    exact hs_first w bb am_zero_left am_zero_left am_zero_left
  rintro J F i ih _ eq x y t ⟨a,u,ha,⟨_,j,m⟩,au⟩ ⟨b,v,hb,⟨_,k,n⟩,bv⟩
    ⟨c,d,hc,⟨_,_,l,read,s⟩,cd⟩
  have step := ih (fun g p q hg => eq g p q (.inl hg)) a b c ha hb hc
  have same := eq i
  exact hs_add w step (hs_first w read
    (am_move w m (same _ _ (.inr rfl) j l) am_refl am_refl)
    (am_move w n (same _ _ (.inr rfl) k l) am_refl am_refl) s) au bv cd

theorem bi_pair_total (w : rw_marked Q e o f M D P) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (total : ∀ i, I i → ∃ A, BiDual Q e o sign I Y i A) (hi : I α) (hj : I β) :
    ∃ x, BiInverse Q e o sign I Y α β x := by
  obtain ⟨A,a⟩ := total α hi
  obtain ⟨B,b⟩ := total β hj
  obtain ⟨x,h⟩ := hs_total w sign (bi_axis w ry a.1) (bi_axis w ry b.1) A.2 B.2
  exact ⟨x,A,B,a,b,h⟩

theorem bi_axis_entry (w : rw_marked Q e o f M D P)
    (h : BiInverse Q e o sign I Y α β x) : Aligned Q e x := by
  obtain ⟨_,_,_,_,p⟩ := h
  exact hs_axis w p

#print axioms bi_coordinates
#print axioms bi_evaluate
#print axioms bi_pair_total
#print axioms bi_axis_entry
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
