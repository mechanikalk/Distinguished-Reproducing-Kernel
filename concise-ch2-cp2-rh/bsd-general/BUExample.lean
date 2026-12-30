import BUZero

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X}

theorem bu_regular (w : rw_marked Q e o f M D P) (na : ¬ SameRow Q A o)
    (mask : BUMask Q e o A o h) : ¬ SameRow Q h o := by
  obtain ⟨n,q,j,k,c,b,g,y,u,l,r,two,en,nn,_,⟨_,aa,ad⟩,bb,jc,kb,gy,uu,ql,nr⟩ := mask
  have hn := ri_two_live w two
  have hq := (count_prime_three w two (an_swap w en)).2.1
  have nc := aq_live w ad na (aq_live w aa na na)
  have ng := aq_live w jc (aq_live w nn hn hn) nc
  have yo := (am_zero w kb).mpr (.inr ((am_zero w bb).mpr (.inl am_refl)))
  have nu := fun uo => ng (am_trans ((rc_add_zero w yo).mp gy) uo)
  exact aq_live w nr hn (aq_live w ql hq (aq_live w uu nu nu))

/-- A whole family of nonsingular examples where an actual rational
    point is present but cannot account for one independent choice. -/
def BUExample (Q : X → X → Prop) (e o A : X) : Prop :=
  (∃ h, BUMask Q e o A o h ∧ ¬ SameRow Q h o) ∧
    BUPoint Q e o A o o o ∧
    (∀ x, BUSpan Q e o A o (fun _ => False) o x ↔ SameRow Q x o) ∧
    ¬ BUFree Q e o A o (fun _ => False) o

theorem bu_example (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (na : ¬ SameRow Q A o) : BUExample Q e o A := by
  obtain ⟨h,mask⟩ := (bu_mask w hA (.inl (rc_null am_refl))).1
  exact ⟨⟨h,mask,bu_regular w na mask⟩,bu_torsion w hA na⟩

#print axioms bu_regular
#print axioms BUExample
#print axioms bu_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
