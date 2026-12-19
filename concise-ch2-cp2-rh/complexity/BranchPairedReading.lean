import BranchCrossing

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

/-- Read the original table through its opposite. Crossing the
    result back recovers the square. The only ambiguity left by this
    mixed reading is precisely the two members of the exchange. -/
theorem branch_paired_reading (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let opposite := fun x y => ∃ a b c g,
      ap_value Q e o x e a ∧ ap_value Q e o x f b ∧
      ap_value Q e o y e c ∧ ap_value Q e o y f g ∧
      IntrinsicSum Q a c o ∧ IntrinsicSum Q b g o
    let cross := fun (U : X → X → Prop) i j => ∃ x, opposite i x ∧ U x j
    let paired := fun U => ReadThrough Q U (cross U)
    ∀ U, SameViews Q U →
      SameViews Q (paired U) ∧ equal (paired U) (cross (ReadThrough Q U U)) ∧
      equal (cross (paired U)) (ReadThrough Q U U) ∧
      ∀ V, SameViews Q V →
        (equal (cross U) (cross V) ↔ equal U V) ∧
        (equal (paired U) (paired V) ↔ equal (ReadThrough Q U U) (ReadThrough Q V V)) ∧
        (equal (paired U) (paired V) ↔ equal U V ∨ equal (cross U) V) := by
  intro equal opposite cross paired U u
  have via := branch_crossing w ee back face sq miss
  have flip := branch_cross_congr Q e o f
  have k := branch_compact w face
  have twice {A B : X → X → Prop} (a : SameViews Q A) (b : SameViews Q B) :
      equal (cross A) (cross B) ↔ equal A B := by
    refine ⟨?_,flip A B⟩
    intro eq i j
    exact ((via A a).2.2.1 i j).symm.trans
      ((flip _ _ eq i j).trans ((via B b).2.2.1 i j))
  have read (A : X → X → Prop) (a : SameViews Q A) :
      equal (paired A) (cross (ReadThrough Q A A)) := by
    have z := branch_product_congr (Q:=Q) (show equal A A from fun _ _ => Iff.rfl) (via A a).2.1
    have assoc := views_associate a a k w.1
    have out := (via _ (views_product w.1 a a)).2.1
    exact fun i j => (z i j).trans ((assoc i j).symm.trans (out i j).symm)
  have su := views_product w.1 u u
  obtain ⟨cu,_,_,diff,other⟩ := via U u
  refine ⟨views_product w.1 u cu,read U u,?_,?_⟩
  · exact fun i j => (flip _ _ (read U u) i j).trans ((via _ su).2.2.1 i j)
  intro V v
  have sv := views_product w.1 v v
  have cmp : equal (paired U) (paired V) ↔ equal (ReadThrough Q U U) (ReadThrough Q V V) := by
    refine Iff.trans ?_ (twice su sv)
    exact ⟨fun eq i j => (read U u i j).symm.trans ((eq i j).trans (read V v i j)),
      fun eq i j => (read U u i j).trans ((eq i j).trans (read V v i j).symm)⟩
  refine ⟨twice u v,cmp,cmp.trans ?_⟩
  constructor
  · intro eq
    exact branch_cover w ee _ U (cross U) su ⟨u,fun _ _ => Iff.rfl⟩ other diff V
      ⟨v,fun i j => (eq i j).symm⟩
  rintro (uv|cv)
  · exact branch_product_congr (Q:=Q) uv uv
  exact fun i j => (other.2 i j).symm.trans (branch_product_congr (Q:=Q) cv cv i j)

#print axioms branch_paired_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
