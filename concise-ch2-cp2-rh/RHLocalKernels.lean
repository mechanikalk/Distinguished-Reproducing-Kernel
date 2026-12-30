import RHLocalCriterion
import RHAreaSelection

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}

/-- A single cubic action on the original directional readings,
    in both orders. The inverse at a pole is treated separately. -/
theorem local_faces (w : rw_marked Q e o f M D P) (loop : Q e e)
    (run : Contact.Reproduce Q e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
      let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o))) := by
  intro S
  have unit (z a : X) : S z e a ↔ ac_shift Q e o z a := by
    have axis {c} (p : ac_shift Q e o z c) : Aligned Q e c := by
      obtain ⟨_,_,_,sq,cube⟩ := p
      exact am_closed w cube (am_closed w sq (ad_axis w sq))
    refine ⟨?_,fun p => ⟨a,p,am_one_right w (axis p)⟩⟩
    rintro ⟨c,p,m⟩
    exact hs_shift_move w p am_refl (am_congr w (am_one_right w (axis p)) m am_refl am_refl)
  have read (x y z : X) := raw_pair loop run w y x z
  constructor
  · intro x y a
    apply (k x y a).trans
    exact ⟨fun ⟨z,h,p⟩ => ⟨z,(read x y z).mpr h,(unit z a).mpr p⟩,
      fun ⟨z,h,p⟩ => ⟨z,(read x y z).mp h,(unit z a).mp p⟩⟩
  intro x y b
  apply (l x y b).trans
  constructor
  · rintro ⟨z,t,c,h,neg,p,⟨co,bo⟩|m⟩
    · exact ⟨z,t,(read x y z).mpr h,neg,.inr ⟨(unit t o).mpr (hs_shift_move w p am_refl co),bo⟩⟩
    exact ⟨z,t,(read x y z).mpr h,neg,.inl ⟨c,p,m⟩⟩
  rintro ⟨z,t,h,neg,⟨c,p,m⟩|⟨p,bo⟩⟩
  · exact ⟨z,t,c,(read x y z).mp h,neg,p,.inr m⟩
  exact ⟨z,t,o,(read x y z).mp h,neg,(unit t o).mp p,.inl ⟨am_refl,bo⟩⟩

/-- On the very same origin and unit the selected tables are both
    the area responses and the forward and reciprocal cubic readings. -/
theorem local_kernels (s : rax_solution Q e K L) (loop : Q e e) :
    ∃ o f, Origin Q o ∧
      (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
      (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
      (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o)))) := by
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨ak,al⟩ := area_agreement w
  exact ⟨o,f,ra_origin w,fun x y a => (k x y a).trans (ak x y a).symm,
    fun x y b => (l x y b).trans (al x y b).symm,
    local_faces w loop (contact_directions s loop).2.2.1 k l⟩

/-- A local reconstruction yields the original solution, and both
    kernels are recorded in it with their determinant readings. -/
theorem local_record (h : WholeReading Q e ∧ (∀ x y, Q x y ↔ RawRead Q e y x e) ∧
    (∃ H i n b, Contact.Paired Q H H ∧ H e i ∧ H i n ∧ H n b ∧ H b e ∧
      ¬ Contact.Row Q e n) ∧
    ∃ R S f, ContactTransport Q R S ∧ R f e ∧ Q f f ∧
      (∀ x u, R x u → ∀ y, Contact.A Q y x → ¬ Q y u) ∧
      (∀ t, Contact.A Q f t → ¬ Origin Q t → ∃ d, Q d e ∧ Q d t) ∧
      ∀ k x a u v, Q k e → Contact.A Q e a → Contact.Agree Q k x a →
      LocalStep Q e f x u → LocalStep Q e f a v → Contact.Agree Q k u v) :
    ∃ K L, rax_solution Q e K L ∧
      hs_member K L (∃ o f, Origin Q o ∧
        (∀ x y a, K x y a ↔ AreaCompact Q e o f x y a) ∧
        (∀ x y b, L x y b ↔ AreaPartner Q e o f x y b) ∧
        (let S (z b a : X) := ∃ c, ac_shift Q e o z c ∧ am_mul Q e o c b a
      (∀ x y a, K x y a ↔ ∃ z, RawRead Q e y x z ∧ S z e a) ∧
      (∀ x y b, L x y b ↔ ∃ z t, RawRead Q e y x z ∧ IntrinsicSum Q z t o ∧
        (S t b e ∨ (S t e o ∧ SameRow Q b o))))) := by
  obtain ⟨loop,K,L,s⟩ := local_solution.mpr h
  exact ⟨K,L,s,(hs_member_rule s _).mp (local_kernels s loop)⟩

#print axioms local_faces
#print axioms local_kernels
#print axioms local_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
