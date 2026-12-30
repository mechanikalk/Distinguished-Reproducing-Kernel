import RHJointReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

/-- Read the compact value and the reciprocal of its partner at the
    same cell, retaining the selected convention at the pole. -/
def EvenCell (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (x y c : X) : Prop :=
  ∃ r l s, K x y r ∧ L x y l ∧ ac_recip Q e o l s ∧ IntrinsicSum Q r s c

theorem joined_total (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    ∃ c, EvenCell Q e o K L x y c := by
  obtain ⟨⟨r,kr,_⟩,l,ll,_⟩ := ac_total w x y
  have read := (lval _ _ _).mpr ll
  obtain ⟨_,_,s,_,_,_,inv⟩ := ll
  obtain ⟨c,rs⟩ := (an_group w).reversible.toProbeSum.total r s
  exact ⟨c,r,l,s,(kval _ _ _).mpr kr,read,hs_inverse_flip w inv,rs⟩

theorem joined_shift (w : rw_marked Q e o f M D P)
    (ab : am_star Q e o a b) (ar : ac_shift Q e o a r) (bs : ac_shift Q e o b s) :
    am_star Q e o r s := by
  obtain ⟨_,_,ea,aa,ac⟩ := ar
  obtain ⟨_,_,eb,bb,bc⟩ := bs
  exact cube_adjoint w (ap_star_add w am_star_one ab ea eb) ⟨_,aa,ac⟩ ⟨_,bb,bc⟩

/-- Both faces are Hermitian on all pairs, including reciprocal zeros. -/
theorem joined_faces (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ x y a b, K x y a → K y x b → am_star Q e o a b) ∧
    (∀ x y a b, L x y a → L y x b → am_star Q e o a b) := by
  constructor
  · intro x y a b ka kb
    obtain ⟨_,xy,ra⟩ := (kval _ _ _).mp ka
    obtain ⟨_,yx,rb⟩ := (kval _ _ _).mp kb
    exact joined_shift w (aq_star w xy yx) ra rb
  intro x y a b la lb
  obtain ⟨_,_,_,xy,neg,ra,ua⟩ := (lval _ _ _).mp la
  obtain ⟨_,_,_,yx,opp,rb,ub⟩ := (lval _ _ _).mp lb
  have star := hs_sign_star (sign := false) w (aq_star w xy yx) neg opp
  exact ac_star_recip w (joined_shift w star ra rb) ua ub

/-- The adjoint reverses the two arguments. There is no restriction
    on the arguments, no spectral parameter and no vanishing test. -/
theorem joined_adjoint (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xy : EvenCell Q e o K L x y a) (yx : EvenCell Q e o K L y x b) :
    am_star Q e o a b := by
  obtain ⟨kc,lc⟩ := joined_faces w kval lval
  obtain ⟨_,_,_,kr,ll,ls,rs⟩ := xy
  obtain ⟨_,_,_,ks,lr,rt,st⟩ := yx
  exact ap_star_add w (kc _ _ _ _ kr ks) (ac_star_recip w (lc _ _ _ _ ll lr) ls rt) rs st

theorem joined_unique (w : rw_marked Q e o f M D P) (kval : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lval : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (a1 : EvenCell Q e o K L x y a) (b1 : EvenCell Q e o K L x y b) : SameRow Q a b := by
  obtain ⟨_,back⟩ := joined_total w kval lval y x
  exact am_star_congr w (joined_adjoint w kval lval back a1)
    (joined_adjoint w kval lval back b1) am_refl

#print axioms EvenCell
#print axioms joined_total
#print axioms joined_shift
#print axioms joined_faces
#print axioms joined_adjoint
#print axioms joined_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
