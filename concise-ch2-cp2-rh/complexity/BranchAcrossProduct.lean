import BranchOutputCounts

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
variable {Y Z C E : X → X → Prop}

/-- Continue through the two-coordinate crossing and compare the
    two sides. The same exchange comparison holds after return.
    For positive products, pairing preserves every distinction. -/
theorem branch_across_product (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let shuffle := fun d R (F G H J : (X → X → Prop) → Prop) =>
      ∀ U, level d R U → ((F U ↔ H U) ∧ (G U ↔ J U)) ∨ ((F U ↔ J U) ∧ (G U ↔ H U))
    let balanced := fun d R (W : ((X → X → Prop) → Prop) → X → X → Prop) =>
      (∀ F, binary d R F → SameViews Q (W F)) ∧
      ∀ F G H J, binary d R F → binary d R G → binary d R H → binary d R J →
        shuffle d R F G H J → equal (ReadThrough Q (W F) (W G)) (ReadThrough Q (W H) (W J))
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    let across := fun (W : ((X → X → Prop) → Prop) → X → X → Prop) F => paired (W F)
    ∀ t n d, IntrinsicSum Q e e t → rpow_at Q e o t n d →
      ∀ R, SameViews Q R → ∀ W, balanced d R W →
        balanced d R (across W) ∧
        ∀ F G, binary d R F → binary d R G →
          (equal (across W F) (across W G) ↔ equal (W F) (W G) ∨ equal (cross (W F)) (W G)) ∧
          ((∃ x, W F x x) → (∃ y, W G y y) →
            (equal (across W F) (across W G) ↔ equal (W F) (W G))) := by
  intro equal move stage level stable binary shuffle balanced opposite cross paired across
  intro t n d two power R r W law
  have factor := branch_factorization w ee t n d two power R r
  obtain ⟨Y,y,eq⟩ := (factor W).mp law
  constructor
  · refine (factor (across W)).mpr
      ⟨fun F => ReadThrough Q (Y F) (ReadThrough Q (Y F) (Links K)),?_,?_⟩
    · intro P fixed cell prod
      have z := y P fixed cell prod
      exact prod _ _ z (prod _ _ z (fixed (Links K) (branch_compact w face)))
    intro F f
    have cmp := branch_product_congr (Q:=Q) (eq F f)
      (show equal (Links K) (Links K) from fun _ _ => Iff.rfl)
    have side := (branch_crossing w ee back face sq miss _ (law.1 F f)).2.1
    exact branch_product_congr (eq F f) (fun x y => (cmp x y).trans (side x y).symm)
  intro F G f g
  have a := law.1 F f
  have b := law.1 G g
  obtain ⟨_,squares,flips⟩ := (branch_paired_reading w ee back face sq miss _ a).2.2.2 _ b
  exact ⟨flips,fun x y => squares.trans
    ⟨branch_positive_cancel w ee a b x y,fun h => branch_product_congr h h⟩⟩

#print axioms branch_across_product
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
