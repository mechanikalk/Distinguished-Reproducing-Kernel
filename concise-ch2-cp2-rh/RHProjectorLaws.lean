import RHBracketSpread
import RHCenterPair
import RHGramReturn
import RHAutomorphyReturn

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
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- A single scalar centers every projector on both signed carriers. -/
def CenterLaws (Q : X → X → Prop) (e o f i j : X) :=
  (∀ sign Z d, hs_form Q e o sign Z Z d → ¬ SameRow Q d o →
    hs_defined Q e (Projector Q e o sign Z) ∧
    hs_defined Q e (CenteredProjection Q e o sign j Z) ∧
    hs_defined Q e (TurnProjection Q e o sign j i Z) ∧
    (∀ t, CarrierTrace Q e o f (Projector Q e o sign Z) t ↔ t = e) ∧
    (∀ k, Aligned Q e k → (CarrierTrace Q e o f (CenteredProjection Q e o sign k Z) o ↔ k = j)) ∧
    (∀ t, CarrierTrace Q e o f (CenteredProjection Q e o sign j Z) t ↔ t = o) ∧
    (∀ t, CarrierTrace Q e o f (TurnProjection Q e o sign j i Z) t ↔ t = o) ∧
    ∀ (A B : X × X), Aligned Q e A.1 → (Projector Q e o sign Z A B ↔
      ∃ s x y, hs_drop Q e o sign A.1 A.2 Z.1 Z.2 s B.1 B.2 x y)) ∧
  (∀ sign Z A B, Projector Q e o sign Z A B → Projector Q e o sign Z B B) ∧
  (∀ sign Z A B C D, Projector Q e o sign Z A B → Projector Q e o sign Z C D →
    ∀ r, hs_form Q e o sign B C r ↔ hs_form Q e o sign A D r) ∧
  (∀ sign Z A B C D, CenteredProjection Q e o sign j Z A B → CenteredProjection Q e o sign j Z C D →
    ∀ r, hs_form Q e o sign B C r ↔ hs_form Q e o sign A D r) ∧
  (∀ sign Z A B C D a b, TurnProjection Q e o sign j i Z A B → TurnProjection Q e o sign j i Z C D →
    hs_form Q e o sign B C a → hs_form Q e o sign A D b → IntrinsicSum Q a b o) ∧
  (∀ sign Z U k A B, hs_smul Q e o k Z U → ¬ SameRow Q k o →
    (Projector Q e o sign Z A B ↔ Projector Q e o sign U A B) ∧
    (CenteredProjection Q e o sign j Z A B ↔ CenteredProjection Q e o sign j U A B) ∧
    (TurnProjection Q e o sign j i Z A B ↔ TurnProjection Q e o sign j i U A B)) ∧
  ∀ sign R Z U A V B W, hs_preserves Q e o sign R → hs_defined Q e R →
    R Z U → R A V → R B W →
    (Projector Q e o sign Z A B ↔ Projector Q e o sign U V W) ∧
    (CenteredProjection Q e o sign j Z A B ↔ CenteredProjection Q e o sign j U V W) ∧
    (TurnProjection Q e o sign j i Z A B ↔ TurnProjection Q e o sign j i U V W)

theorem center_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) :
    ∃ a b j, IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ am_mul Q e o j b e ∧
      am_star Q e o j j ∧ (∀ k, am_mul Q e o k b e → k = j) ∧ CenterLaws Q e o f i j := by
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨a,ee⟩ := add e e
  obtain ⟨b,ae⟩ := add a e
  obtain ⟨j,jb,jj,single⟩ := center_unique w pin ee ae
  have rj := ad_axis w jb
  have ri := turn_axis w hi
  refine ⟨a,b,j,ee,ae,jb,jj,single,?_,fun _ _ _ _ => projector_idempotent w,
    fun _ _ _ _ _ _ => projector_adjoint w,fun _ _ _ _ _ _ => centered_adjoint w jj,
    fun _ _ _ _ _ _ _ _ => turned_skew w jj hi,?_,?_⟩
  · intro sign Z d zz nd
    refine ⟨projector_axes w zz nd,centered_total w zz nd rj,turned_total w zz nd rj ri,
      fun _ => projector_trace w pin zz nd,?_,fun _ => centered_trace w pin zz nd ee ae jb,
      fun _ => turned_trace w pin zz nd ee ae jb ri,fun A B => projector_drop (A:=A) (B:=B) w zz nd⟩
    intro k rk
    refine (center_test w pin zz nd rk ee ae).trans ⟨single k,?_⟩
    intro eq
    subst k
    exact jb
  · intro sign Z U k A B kz nk
    exact ⟨projector_descent w kz nk,centered_descent w kz nk,turned_descent w kz nk⟩
  intro sign R Z U A V B W law all zu av bw
  exact ⟨projector_covariance w law all zu av bw,centered_covariance w law all zu av bw,
    turned_covariance w law all zu av bw⟩

def ProjectorLaws (Q : X → X → Prop) (e o f i : X) (K L : X → X → X → Prop) :=
  GramLaws Q e o f K L ∧ AutomorphyLaws Q e o K L ∧
  (∀ sign (ι : Type) (Y : ι → X × X) α H, EdgeWord Q e o α α H →
    (∃ R, ProjectionProduct Q e o sign Y α α H R) ∧
    ∀ R, ProjectionProduct Q e o sign Y α α H R →
      (∀ (Y' : ι → X × X), (∀ n, ∃ l, ¬ SameRow Q l o ∧ hs_smul Q e o l (Y n) (Y' n)) →
        ∃ S, ProjectionProduct Q e o sign Y' α α H S ∧
          (∀ A B, R A B ↔ S A B) ∧ ∀ t, CarrierTrace Q e o f R t ↔ CarrierTrace Q e o f S t) ∧
      ((∀ m, Aligned Q e (Y m).1) → (∀ m, ¬ hs_form Q e o sign (Y m) (Y m) o) →
        ∀ t, (CarrierTrace Q e o f R t ↔
          H (fun m n => OutgoingRatio Q e o (hs_form Q e o sign) (Y m) (Y n)) t) ∧
        (CycleProduct Q e o sign Y H t ↔ CarrierTrace Q e o f R t ∧ ¬ SameRow Q t o))) ∧
  (∀ sign A B C r, GramLoop Q e o sign A B C r → ∀ t,
    CarrierTrace Q e o f (Chain (Chain (Projector Q e o sign A) (Projector Q e o sign B))
      (Projector Q e o sign C)) t ↔ t = r) ∧
  ∃ a b j, IntrinsicSum Q e e a ∧ IntrinsicSum Q a e b ∧ am_mul Q e o j b e ∧
    am_star Q e o j j ∧ (∀ k, am_mul Q e o k b e → k = j) ∧ CenterLaws Q e o f i j ∧
    ∀ sign (A B : X × X) q r, hs_read Q e o sign A.1 A.2 B.1 B.2 q r →
      (∀ t, CarrierTrace Q e o f (Chain (Projector Q e o sign A) (Projector Q e o sign B)) t ↔ t = r) ∧
      (∀ t, CarrierTrace Q e o f (Chain (CenteredProjection Q e o sign j A)
        (CenteredProjection Q e o sign j B)) t ↔ IntrinsicSum Q j t r) ∧
      (∃ k, BracketSpread Q e o f sign A B k ∧
        ∀ k', BracketSpread Q e o f sign A B k' → SameRow Q k' k) ∧
      ∀ k, BracketSpread Q e o f sign A B k ↔ ∃ x, am_mul Q e o r q x ∧ hs_sign Q o sign x k

theorem projector_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : ProjectorLaws Q e o f i K L := by
  obtain ⟨a,b,j,ee,ae,jb,jj,single,law⟩ := center_laws w pin hi
  refine ⟨gram_laws w pin k' l',automorphy_laws w pin k' l',?_,
    fun _ _ _ _ _ h _ => projector_loop_trace w pin h,a,b,j,ee,ae,jb,jj,single,law,?_⟩
  · intro sign ι Y α H path
    refine ⟨word_projection path sign Y,?_⟩
    intro R p
    exact ⟨fun _ change => projection_product_gauge w change p,
      fun ra na _ => ⟨projection_trace w pin ra na p,projection_cycle w pin ra na p⟩⟩
  intro sign A B q r read
  have pair := ((gram_read (A₁:=A) (A₂:=B) w).mp read).1
  exact ⟨fun _ => projector_pair_trace w pin pair,fun _ => centered_pair_trace w pin ee ae jb pair,
    bracket_reading (A:=A) (B:=B) w pin read,fun _ => bracket_spread (A:=A) (B:=B) w pin read⟩

#print axioms CenterLaws
#print axioms center_laws
#print axioms ProjectorLaws
#print axioms projector_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
