import SignedBasis

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The wrong orientation would make the third coordinate both linear
    and conjugate-linear. Test at the unit and at the recovered quarter-turn. -/
theorem hp_orientation (w : rw_marked Q e o f M D P) (sign : Bool) :
    ¬ ∃ a p, ∀ l z, Aligned Q e l → am_mul Q e o l f z →
      hs_pair Q e o sign a p o z l := by
  rintro ⟨a,p,h⟩
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,ie,_,_,_,_,ne,ij,_⟩ := an_quarter w en
  have ri := ad_axis w ie
  obtain ⟨z,iz,_⟩ := am_total w ri f
  have unit := h e f am_unit am_one_left
  have scaled := hs_second w unit ij (am_zero_right w ri) iz
    (am_one_right w (am_star_axis w (am_star_rev w ij)))
  exact ne (hs_unique w (h i z ri iz) scaled)

/-- With the first two coordinate vectors fixed, the alternating
    product is the third unit vector. -/
theorem hp_standard (w : rw_marked Q e o f M D P) :
    hp_wedge Q e o (e,o,o) (o,e,o) (o,o,e) := by
  have g := an_group w
  have oo := (g.reversible.toProbeSum.zero g.origin o).1
  exact ⟨⟨o,o,am_zero_left,am_zero_left,oo⟩,
    ⟨o,o,am_zero_left,am_one_left,oo⟩,
    ⟨e,o,am_one_left,am_zero_left,(g.reversible.toProbeSum.zero g.origin e).1⟩⟩

theorem hp_wrong_slot (w : rw_marked Q e o f M D P) (sign : Bool) :
    ¬ ∃ a p, ∀ (C U : X × X × X) z r,
      hp_wedge Q e o (e,o,o) (o,e,o) C → hp_coords Q e o f U z → hp_dot Q e o U C r →
      hs_pair Q e o sign a p U.1 z r := by
  rintro ⟨a,p,h⟩
  apply hp_orientation w sign
  refine ⟨a,p,?_⟩
  intro l z rl lz
  have g := an_group w
  have ol := (g.reversible.toProbeSum.zero g.origin l).1
  have coords : hp_coords Q e o f (o,o,l) z :=
    ⟨⟨am_null w,am_null w,rl⟩,z,lz,(g.reversible.toProbeSum.zero g.origin z).1⟩
  have dot : hp_dot Q e o (o,o,l) (o,o,e) l :=
    ⟨o,o,l,l,am_zero_left,am_zero_left,am_one_right w rl,ol,ol⟩
  exact h (o,o,e) (o,o,l) z l (hp_standard w) coords dot

/-- Agreement of a signed functional on the three basis vectors suffices.
    Testing all scalar triples is convenient for the uniqueness statement. -/
theorem hp_separate (w : rw_marked Q e o f M D P)
    (tp : hp_coords Q e o f T p) (zs : hp_coords Q e o f Z s)
    (h : ∀ (A : X × X × X) x i j, hp_coords Q e o f A x →
      hs_pair Q e o sign A.1 x T.1 p i → hs_pair Q e o sign A.1 x Z.1 s j → SameRow Q i j) :
    hp_same Q T Z ∧ SameRow Q p s := by
  obtain ⟨C,tc,_⟩ := hp_correct_total w sign tp.1
  obtain ⟨W,zw,_⟩ := hp_correct_total w sign zs.1
  have ct := hp_correct_rev w tc
  have wz := hp_correct_rev w zw
  have test {A : X × X × X} {i j : X} (ha : hp_axes Q e A)
      (ai : hp_dot Q e o A C i) (aj : hp_dot Q e o A W j) : SameRow Q i j := by
    obtain ⟨x,xa⟩ := hp_coords_total w ha
    exact h A x i j xa (hp_evaluate w xa tp ct ai) (hp_evaluate w xa zs wz aj)
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have h₀ : hp_axes Q e (e,o,o) := ⟨am_unit,am_null w,am_null w⟩
  have h₁ : hp_axes Q e (o,e,o) := ⟨am_null w,am_unit,am_null w⟩
  have h₂ : hp_axes Q e (o,o,e) := ⟨am_null w,am_null w,am_unit⟩
  have d₀ (B : X × X × X) : hp_dot Q e o (e,o,o) B B.1 :=
    ⟨B.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero B.1).2⟩
  have d₁ (B : X × X × X) : hp_dot Q e o (o,e,o) B B.2.1 :=
    ⟨o,B.2.1,o,B.2.1,am_zero_left,am_one_left,am_zero_left,(zero B.2.1).2,(zero B.2.1).1⟩
  have d₂ (B : X × X × X) : hp_dot Q e o (o,o,e) B B.2.2 :=
    ⟨o,o,B.2.2,B.2.2,am_zero_left,am_zero_left,am_one_left,(zero B.2.2).1,(zero B.2.2).1⟩
  have eq₀ := test h₀ (d₀ C) (d₀ W)
  have eq₁ := test h₁ (d₁ C) (d₁ W)
  have eq₂ := test h₂ (d₂ C) (d₂ W)
  obtain ⟨_,_,a,b,c,d',e'⟩ := ct
  obtain ⟨_,_,i,j,k,l,m⟩ := wz
  have same₀ := am_star_congr w a i eq₀
  have same₁ := hs_sign_unique w d' l (am_star_congr w b j eq₁)
  have same₂ := hs_sign_unique w e' m (am_star_congr w c k eq₂)
  obtain ⟨_,tf,sum⟩ := tp.2
  obtain ⟨_,zf,add⟩ := zs.2
  exact ⟨⟨same₀,same₁,same₂⟩,g.single
    ((ag_rows w same₁ (am_congr w tf zf same₂ am_refl) am_refl).mp sum) add⟩

#print axioms hp_orientation
#print axioms hp_standard
#print axioms hp_wrong_slot
#print axioms hp_separate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
