import BMagReturn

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- A prime cannot divide its own successor, even with a signed quotient. -/
theorem blong_successor (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pr : IntrinsicSum Q p e r) : ¬ BPEven Q e o p r := by
  intro hit
  exact bp_odd_one w hp (bp_even_diff w hit (bhc_signed (cd_self w hp.1)) (an_swap w pr))

/-- Extend the clearing through the next index while retaining
    exactly one factor of the chosen prime. -/
theorem blong_cover (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pr : IntrinsicSum Q p e r) :
    ∃ m l, rc_count Q e o m ∧ ¬ CountDvd Q e o p m ∧ am_mul Q e o p m l ∧
      rc_count Q e o l ∧ ¬ SameRow Q l o ∧ BACovers Q e o r l := by
  obtain ⟨a,b,ha,miss,pa,hb,nb,cover⟩ := bcn_residue_cover w hp
  have hr := rc_succ hp.1 pr
  obtain ⟨m,hm,ar⟩ := cd_mul w ha hr
  obtain ⟨l,hl,br⟩ := cd_mul w hb hr
  refine ⟨m,l,hm,?_,bhc_assoc w pa ar br,hl,aq_live w br nb (roc_live w hp.1 pr),?_⟩
  · intro hit
    exact blong_successor w hp pr (bhc_signed ((count_euclid w hp ha hr ar hit).resolve_left miss))
  intro d hd nd dr
  rcases hs_row_cases w d r with eq|ne
  · exact ⟨b,hb,am_move w (aq_comm w br (cd_axis w hr)) (am_rev eq) am_refl am_refl⟩
  exact cd_trans w (cover d hd nd (bqh_back w pr dr ne)) ⟨r,hr,br⟩

/-- The square endpoint times the cut also misses the prime. -/
theorem blong_coprime (w : rw_marked Q e o f M D P)
    (hp : CountPrime Q e o p) (pr : IntrinsicSum Q p e r)
    (rr : am_mul Q e o r r n) (nr : am_mul Q e o n r t) : ¬ BPEven Q e o p t := by
  have hr := rc_succ hp.1 pr
  have odd := blong_successor w hp pr
  have square := bp_odd_product w hp (.inl hr) (.inl hr) odd odd rr
  exact bp_odd_product w hp (.inl (count_mul w hr hr rr)) (.inl hr) square odd nr

#print axioms blong_successor
#print axioms blong_cover
#print axioms blong_coprime
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
