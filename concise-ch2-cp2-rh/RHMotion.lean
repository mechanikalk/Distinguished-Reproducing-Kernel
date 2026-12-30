import RHGeneration
import RHPrime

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

variable {H : X → X → Prop}

/-- Two distinguishable rows exchanged by one side of a paired motion. -/
def Interchange (Q : X → X → Prop) (e n : X) : Prop :=
  ¬SameRow Q e n ∧ ∃ A B, pmv_pair Q A B ∧ A e n ∧ A n e

/-- Starting at the mark, two steps reach the other row of an interchange. -/
def RootMotion (Q : X → X → Prop) (e : X) (H : X → X → Prop) : Prop :=
  ∃ J i n, pmv_pair Q H J ∧ H e i ∧ H i n ∧ Interchange Q e n

/-- Closure under just the indicated forward motion. -/
def Visit (H : X → X → Prop) (e x : X) : Prop :=
  ∀ S : X → Prop, S e → (∀ a b, S a → H a b → S b) → S x

theorem interchange_iff (w : rw_marked Q e o f M D P) :
    Interchange Q e n ↔ IntrinsicSum Q e n o := by
  constructor
  · rintro ⟨ne,A,B,pair,en,ne'⟩
    have nn : am_mul Q e o n n e := .inr ⟨A,B,pair,en,ne'⟩
    exact (an_order_two w nn).resolve_left ne
  intro en
  have nn := (an_left w en).mpr (an_swap w en)
  exact ⟨an_distinct w en,nn.resolve_left (fun h => am_one_live w h.2)⟩

theorem root_exists (w : rw_marked Q e o f M D P) : ∃ H, RootMotion Q e H := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,_,pair,ei,ii,_⟩ := an_quarter w en
  exact ⟨am_mul Q e o i,_,i,n,pmv_of pair,ei,ii,(interchange_iff w).mpr en⟩

theorem root_data (w : rw_marked Q e o f M D P) (h : RootMotion Q e H) :
    ∃ i, Turn Q e o i ∧ H e i ∧ (∀ x, ∃ y, H x y) ∧
      ∀ {x y}, H x y → am_mul Q e o i x y := by
  obtain ⟨J,i,n,pair,ei,step,sw⟩ := h
  exact ⟨i,⟨n,(interchange_iff w).mp sw,.inr ⟨H,J,pair,ei,step⟩⟩,ei,
    pair.1.1,fun xy => .inr ⟨H,J,pair,ei,xy⟩⟩

theorem root_period (w : rw_marked Q e o f M D P) (h : RootMotion Q e H)
    (xy : H x y) (yu : H y u) (uv : H u v) (vz : H v z) :
    SameRow Q x z ∧ (¬SameRow Q x o → ¬SameRow Q x y ∧ ¬SameRow Q x u ∧ ¬SameRow Q x v) := by
  obtain ⟨_,⟨_,en,ii⟩,_,_,mul⟩ := root_data w h
  exact an_exact w en ii (mul xy) (mul yu) (mul uv) (mul vz)

theorem root_opposite (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) (rx : Aligned Q e x) (xy : IntrinsicSum Q x y o) :
    ∃ u, H x u ∧ H u y := by
  obtain ⟨_,⟨_,en,ii⟩,_,total,mul⟩ := root_data w h
  obtain ⟨u,xu⟩ := total x
  obtain ⟨v,uv⟩ := total u
  have vy := an_unique w (an_twice w en ii (mul xu) (mul uv)) xy
  have eq : v = y := pin (rw_exact pin (az_diff_axis w rx (am_null w) xy)) vy
  subst v
  exact ⟨u,xu,uv⟩

theorem visit_unit (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) (hi : Turn Q e o i) (ei : H e i) :
    Visit H e x ↔ LatticeUnit Q e o i x := by
  constructor
  · intro path
    obtain ⟨J,_,_,pair,_,_,_⟩ := h
    apply path _ ((four_units w hi e).mpr (.inl am_refl))
    intro a b ha ab
    exact unit_product w hi ((four_units w hi i).mpr (.inr (.inr (.inl am_refl)))) ha
      (.inr ⟨H,J,pair,ei,ab⟩)
  intro hx S se step
  have neg {a b : X} (ra : Aligned Q e a) (sa : S a) (ab : IntrinsicSum Q a b o) : S b := by
    obtain ⟨c,ac,cb⟩ := root_opposite w pin h ra ab
    exact step c b (step a c sa ac) cb
  have si := step e i se ei
  rcases (four_units w hi x).mp hx with eq|ex|eq|ix
  · have xe : x = e := pin (.inl rfl) (am_rev eq)
    subst x
    exact se
  · exact neg am_unit se ex
  · have xi : x = i := pin (rw_exact pin (turn_axis w hi)) (am_rev eq)
    subst x
    exact si
  exact neg (turn_axis w hi) si ix

theorem root_iff_turn (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∀ k, (∃ H, RootMotion Q e H ∧ H e k) ↔ Turn Q e o k := by
  have mark {a b : X} (ra : Aligned Q e a) (ab : am_mul Q e o a e b) : b = a :=
    pin (rw_exact pin ra) (am_congr w ab (am_one_right w ra) am_refl am_refl)
  intro k
  constructor
  · rintro ⟨H,h,ek⟩
    obtain ⟨t,ht,_,_,mul⟩ := root_data w h
    have eq := mark (turn_axis w ht) (mul ek)
    subst t
    exact ht
  rintro ⟨n,en,kk⟩
  obtain ⟨t,_,kt,_,_⟩ := am_star_total w (ad_axis w kk)
  have pair := pmv_of (an_simultaneous w en kk kt)
  have ek := am_one_right w (ad_axis w kk)
  exact ⟨am_mul Q e o k,⟨_,k,n,pair,ek,kk,(interchange_iff w).mpr en⟩,ek⟩

/-- Keep the supplied unit and origin when classifying both turns. -/
theorem turns_at (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    ∃ i j, Origin Q o ∧ ¬ SameRow Q i j ∧
      (∀ k, (∃ H, RootMotion Q e H ∧ H e k) ↔ k = i ∨ k = j) ∧
      (∀ H J, RootMotion Q e H → RootMotion Q e J →
        ∀ a b, H e a → J e b → a ≠ b → ∀ x y z, H x y → J y z → SameRow Q x z) ∧
      ∀ H, RootMotion Q e H → ∀ x y u v z, H x y → H y u → H u v → H v z →
        SameRow Q x z ∧ (¬ SameRow Q x o →
          ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,ij,_,ne,adj,neg,_,_,ji,_⟩ := an_quarter w en
  have ri := ad_axis w ii
  have rj := am_star_axis w (am_star_rev w adj)
  obtain ⟨_,jj,_⟩ := am_total w rj j
  have sq := am_move w jj am_refl am_refl
    (am_star_congr w (ac_star_product w adj adj ii jj) (an_self w en) am_refl)
  have classify : ∀ k, (∃ H, RootMotion Q e H ∧ H e k) ↔ k = i ∨ k = j := by
    intro k
    apply (root_iff_turn w pin k).trans
    constructor
    · rintro ⟨m,em,kk⟩
      rcases rr_square_split w ii (am_move w kk am_refl am_refl (an_unique w em en)) with r|s
      · exact .inl (pin (rw_exact pin ri) (am_rev r))
      exact .inr (pin (rw_exact pin rj) (an_unique w s neg))
    rintro (rfl|rfl)
    · exact ⟨n,en,ii⟩
    exact ⟨n,en,sq⟩
  refine ⟨i,j,ra_origin w,ne,classify,?_,fun _ root _ _ _ _ _ => root_period w root⟩
  intro A B ha hb a b ea eb diff x y z xy yz
  have ba : am_mul Q e o b a e := by
    rcases (classify a).mp ⟨A,ha,ea⟩ with rfl|rfl <;>
      rcases (classify b).mp ⟨B,hb,eb⟩ with rfl|rfl
    · exact (diff rfl).elim
    · exact ji
    · exact ij
    exact (diff rfl).elim
  obtain ⟨C,_,_,pa,_⟩ := ha
  obtain ⟨D',_,_,pb,_⟩ := hb
  exact am_assoc w ba (.inr ⟨A,C,pa,ea,xy⟩) am_one_left (.inr ⟨B,D',pb,eb,yz⟩)

/-- The original contact datum forces two possible images of the mark.
    Opposite choices undo one another on every row. The statement uses
    neither an arithmetic operation nor a test of the period of a table. -/
theorem forced_turns (h : Concise.ContactInput.datum Q) :
    ∃ e o i j, Origin Q o ∧ ¬ SameRow Q i j ∧
      (∀ k, (∃ H, RootMotion Q e H ∧ H e k) ↔ k = i ∨ k = j) ∧
      (∀ H J, RootMotion Q e H → RootMotion Q e J →
        ∀ a b, H e a → J e b → a ≠ b → ∀ x y z, H x y → J y z → SameRow Q x z) ∧
      ∀ H, RootMotion Q e H → ∀ x y u v z, H x y → H y u → H u v → H v z →
        SameRow Q x z ∧ (¬ SameRow Q x o →
          ¬ SameRow Q x y ∧ ¬ SameRow Q x u ∧ ¬ SameRow Q x v) := by
  obtain ⟨e,⟨o,f,M,D,P,w⟩,pin⟩ := rw_comparison.mp (op_prior.mpr h)
  exact ⟨e,o,turns_at w pin⟩

#print axioms turns_at
#print axioms forced_turns
#print axioms root_iff_turn
#print axioms interchange_iff
#print axioms root_exists
#print axioms root_data
#print axioms root_period
#print axioms root_opposite
#print axioms visit_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
