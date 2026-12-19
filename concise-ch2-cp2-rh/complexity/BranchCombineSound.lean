import BranchCombine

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

/-- Every allowed order and every choice of contact give the same
    result. Each intermediate product is again a repeatable table.
    The proof proceeds from the contacts and the product law alone. -/
theorem branch_combine_sound (w : rw_marked Q e o f M D P) (ee : Q e e)
    (back : ∀ i j, Q i j ↔ Links L i j)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x)
    (sq : ∀ i j, ReadThrough Q (Links K) (Links K) i j ↔ Q i j)
    (miss : ¬ Links K e e)
    (turn : ∃ I, SameViews Q I ∧ ∀ i j, ReadThrough Q I I i j ↔ Links K i j) :
    let equal := fun A B : X → X → Prop => ∀ i j, A i j ↔ B i j
    let move := fun (A : X → X → Prop) i j => ∀ k, A i k ↔ Q j k
    let stage := fun d x T => SameViews Q T ∧ ∃ a, move T e a ∧ rpow_at Q e o a d x
    let level := fun d R T => SameViews Q R ∧ ∃ x, move R e x ∧ stage d x T
    let root := fun A B => SameViews Q B ∧ equal (ReadThrough Q B B) A
    let stable := fun F : (X → X → Prop) → Prop => ∀ U V, equal U V → (F U ↔ F V)
    let binary := fun d R (F : (X → X → Prop) → Prop) =>
      stable F ∧ ∀ U, level d R U → F U ∨ ¬ F U
    let finds := fun d R (P : (X → X → Prop) → Prop) => ∃ U, level d R U ∧ P U
    let blank := fun T : X → X → Prop => ∀ i j, ¬ T i j
    let named := fun T => SameViews Q T ∨ blank T
    let repeats := fun A => named A ∧ equal (ReadThrough Q A A) A
    let query := fun S i j V => ReadThrough Q V (ReadThrough Q S V) i j
    let avoids := fun (B : X → Prop) U => ∀ j, B j → ¬ query Q e j U
    let single := fun m R (B : X → Prop) =>
      binary m R (avoids B) ∧ (∀ j, B j ∨ ¬ B j) ∧
      ∀ U, level m R U → (∃ j, query Q e j U) ∧
        ∀ j, query Q e j U → (avoids B U ↔ ¬ B j)
    let combines := fun m R W =>
      ∀ H : X → (X → X → Prop) → ((X → Prop) → X → X → Prop) → Prop,
        (∀ k A j, IntrinsicSum Q e e k → SameViews Q A → A e j →
          H k A (fun B i u => Q i u ∧ B j)) →
        (∀ k l A S T Y Z, IntrinsicSum Q k k l → SameViews Q A →
          root A S → root A T → ¬ equal S T → H k S Y → H k T Z →
          H l A (fun B => ReadThrough Q (Y B) (Z B))) →
        H m R W
    ∀ m R W, combines m R W → rc_count Q e o m ∧
      ∀ B, single m R B → repeats (W B) ∧ (blank (W B) → finds m R (avoids B)) ∧
        ∀ i j, W B i j ↔ Q i j ∧ ¬ finds m R (avoids B) := by
  intro equal move stage level root stable binary finds blank named repeats query avoids single combines
  intro m R W built
  have he : rc_count Q e o e :=
    rc_succ (rc_null am_refl) (((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1)
  obtain ⟨bits,mul⟩ := branch_repeatable w ee
  refine built (fun k A Y => rc_count Q e o k ∧
    ∀ B, single k A B → repeats (Y B) ∧ (blank (Y B) → finds k A (avoids B)) ∧
      ∀ i j, Y B i j ↔ Q i j ∧ ¬ finds k A (avoids B)) ?_ ?_
  · intro k A j pair a p
    refine ⟨branch_add w he he pair,?_⟩
    intro B b
    have hit (U : X → X → Prop) (u : level k A U) : query Q e j U := by
      obtain ⟨v,z⟩ := (branch_project w e k he pair A U).mp u
      have eq := ((branch_leaf w ee).1 A a _).mp z
      have entry := ((branch_target_cover w ee back face sq miss A a).2 j).mp p
      exact ((branch_query w ee back face sq miss Q (views_self Q) e j).2.2 U v).mpr
        (fun x y => (entry x y).trans (eq x y))
    obtain ⟨lift,up,_⟩ := branch_orientation w ee face turn
    have here := (branch_root_level w e k he pair A _ _ (up A a)).mpr
      (((branch_leaf w ee).1 A a A).mpr (fun _ _ => Iff.rfl))
    have law : B j ↔ ¬ finds k A (avoids B) := by
      constructor
      · rintro h ⟨U,u,y⟩
        exact y j h (hit U u)
      exact fun no => (b.2.1 j).resolve_right (fun off =>
        no ⟨lift A,here,((b.2.2 _ here).2 j (hit _ here)).mpr off⟩)
    have witness (nil : blank (fun i u => Q i u ∧ B j)) : finds k A (avoids B) :=
      ⟨lift A,here,((b.2.2 _ here).2 j (hit _ here)).mpr (fun h => nil e e ⟨ee,h⟩)⟩
    refine ⟨(bits _).mpr ?_,witness,fun _ _ =>
      ⟨fun h => ⟨h.1,law.mp h.2⟩,fun h => ⟨h.1,law.mpr h.2⟩⟩⟩
    rcases b.2.1 j with yes|no
    · exact .inl (fun _ _ => ⟨fun h => h.1,fun h => ⟨h,yes⟩⟩)
    exact .inr (fun _ _ h => no h.2)
  intro k l A S T Y Z kk a s t apart left right
  have first := branch_front w ee left.1 kk A a
  refine ⟨branch_add w left.1 left.1 kk,?_⟩
  intro B b
  have child (U : X → X → Prop) (rt : root A U) : single k U B := by
    have sub (V : X → X → Prop) (v : level k U V) := (first V).mpr ⟨U,rt,v⟩
    exact ⟨⟨b.1.1,fun V v => b.1.2 V (sub V v)⟩,b.2.1,fun V v => b.2.2 V (sub V v)⟩
  obtain ⟨y,wy,yp⟩ := left.2 B (child S s)
  obtain ⟨z,wz,zp⟩ := right.2 B (child T t)
  have lift (U : X → X → Prop) (rt : root A U) (no : ¬ finds l A (avoids B)) :
      ¬ finds k U (avoids B) := by
    rintro ⟨V,v,h⟩
    exact no ⟨V,(first V).mpr ⟨U,rt,v⟩,h⟩
  obtain ⟨rep,test⟩ := mul _ _ y z
  have up (U : X → X → Prop) (rt : root A U) : finds k U (avoids B) → finds l A (avoids B) := by
    rintro ⟨V,v,p⟩
    exact ⟨V,(first V).mpr ⟨U,rt,v⟩,p⟩
  refine ⟨rep,?_,?_⟩
  · intro nil
    rcases (bits _).mp y with yq|yn
    · rcases (bits _).mp z with zq|zn
      · exact (nil e e ((test e e).mpr ⟨ee,(yq e e).mpr ee,(zq e e).mpr ee⟩)).elim
      exact up T t (wz zn)
    exact up S s (wy yn)
  intro i j
  refine (test i j).trans ?_
  constructor
  · rintro ⟨p,u,v⟩
    refine ⟨p,?_⟩
    rintro ⟨V,h,g⟩
    obtain ⟨U,rt,_,x,ex,out⟩ := (first V).mp h
    rcases branch_cover w ee A S T a s t apart U rt with su|tu
    · exact ((yp e e).mp u).2 ⟨V,⟨s.1,x,fun j => (su e j).trans (ex j),out⟩,g⟩
    exact ((zp e e).mp v).2 ⟨V,⟨t.1,x,fun j => (tu e j).trans (ex j),out⟩,g⟩
  exact fun h => ⟨h.1,(yp e e).mpr ⟨ee,lift S s h.2⟩,(zp e e).mpr ⟨ee,lift T t h.2⟩⟩

#print axioms branch_combine_sound
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
