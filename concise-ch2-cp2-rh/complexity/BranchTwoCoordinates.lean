import BranchClassCount

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

variable {A B U V W : X → X → Prop} {i j k m : X}
variable {F G H : (X → X → Prop) → Prop} {l p q h : X}

/-- Read the same pair of coordinates at opposite first arguments.
    The change of sign on both coordinates is equivalent to the match
    of entire rows on the two selected faces. -/
theorem branch_two_coordinates (w : rw_marked Q e o f M D P)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    (∀ x, ∃ y, opposite x y ∧ ∀ z, opposite x z ↔ SameRow Q y z) ∧
    ∀ x y, (opposite x y ↔ IntrinsicSum Q x y o) ∧
      (opposite x y ↔ ∀ i, Links K x i ↔ Links L y i) := by
  intro opposite
  have g := an_group w
  have test (x y : X) : opposite x y ↔ IntrinsicSum Q x y o := by
    constructor
    · rintro ⟨a,b,c,d,xa,xb,yc,yd,ac,bd⟩
      obtain ⟨v,xv,_⟩ := g.inverse x
      have vy := (branch_coordinates w (hs_negate_pair w xv ac xa)
        (hs_negate_pair w xv bd xb) y).mpr ⟨yc,yd⟩
      exact (ag_rows w am_refl vy am_refl).mp xv
    intro xy
    obtain ⟨a,b,xa,xb,_⟩ := ah_coordinates w x
    obtain ⟨c,ac,_⟩ := g.inverse a
    obtain ⟨d,bd,_⟩ := g.inverse b
    exact ⟨a,b,c,d,xa,xb,hs_negate_pair w xy ac xa,hs_negate_pair w xy bd xb,ac,bd⟩
  constructor
  · intro x
    obtain ⟨y,xy,_⟩ := g.inverse x
    exact ⟨y,(test x y).mpr xy,fun z => (test x z).trans
      ⟨fun xz => g.cancel xy xz am_refl,fun yz => (ag_rows w am_refl yz am_refl).mp xy⟩⟩
  intro x y
  refine ⟨test x y,(test x y).trans ((face x y).trans ?_)⟩
  exact ⟨fun h i => (h i).trans (back y i),fun h i => (h i).trans (back y i).symm⟩

/-- At matched coordinates the selected values are reciprocal. The
    corresponding actions undo one another exactly off the contact.
    At a contact both values vanish and the inverse law fails. -/
theorem branch_reciprocal (w : rw_marked Q e o f M D P) (ee : Q e e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    ∀ x n, opposite x n → ∀ y, ∃ c b, K x y c ∧ L n y b ∧
      (∀ a, K x y a → SameRow Q a c) ∧ (∀ a, L n y a → SameRow Q a b) ∧
      ac_recip Q e o c b ∧ ac_recip Q e o b c ∧
      (SameRow Q c o ↔ Links K x y) ∧ (SameRow Q b o ↔ Links L n y) ∧
      ((∀ p z, am_mul Q e o c p z ↔ am_mul Q e o b z p) ↔ ¬ Links K x y) := by
  intro opposite x n pair y
  obtain ⟨test,rows⟩ := (branch_two_coordinates w back face).2 x n
  have nx := an_swap w (test.mp pair)
  obtain ⟨⟨c,kc,only⟩,_⟩ := ac_total w x y
  obtain ⟨_,b,lb,one⟩ := ac_total w n y
  have cb := (ac_dual_iff w nx kc).mp lb
  have co : SameRow Q c o ↔ Links K x y := by
    refine Iff.trans ?_ ((ac_vanish w).1 ee |>.1 n y |>.trans
      ((back n y).trans (rows.mp pair y).symm))
    exact ⟨fun z => (ac_dual_iff w nx kc).mpr (.inl ⟨z,am_refl⟩),
      fun z => (ac_recip_zero w ((ac_dual_iff w nx kc).mp z)).mp am_refl⟩
  refine ⟨c,b,(k x y c).mpr kc,(l n y b).mpr lb,fun a z => only a ((k x y a).mp z),
    fun a z => one a ((l n y a).mp z),cb,hs_inverse_flip w cb,co,
    (ac_recip_zero w cb).trans (co.trans (rows.mp pair y)),?_⟩
  constructor
  · intro inv hit
    have z := (co.mpr hit)
    have ce := am_move w (am_zero_left (x:=e)) (am_rev z) am_refl am_refl
    exact am_one_live w ((am_zero w ((inv e o).mp ce)).mpr (.inr am_refl))
  intro live
  exact act_reciprocal w (cb.resolve_left (fun z => live (co.mp z.1)))

#print axioms branch_two_coordinates
#print axioms branch_reciprocal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
