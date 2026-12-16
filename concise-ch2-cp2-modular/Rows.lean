import Opposites

run_cmd ProofLoader.load "Rows"

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X Y : Type} {Q : X → X → Prop} {W : Y → Y → Prop}
variable {F : X → Y → Prop} {e : X} {i : Y}
variable {K L : X → X → X → Prop} {U V : Y → Y → Y → Prop}

/-- Pull a solution back along a row presentation. Both table arguments
    and the result are transported. No uniqueness of the old names is used. -/
theorem hs_row_pull (d : Bridge Q W F) (di : F e i)
    (k : ir_carry F K U) (l : ir_carry F L V) (s : rax_solution W i U V) :
    rax_solution Q e K L := by
  obtain ⟨a,b,_,_,_,w,u,v⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨o,ho⟩ := d.right a
  obtain ⟨f,hf⟩ := d.right b
  refine rax_solution_iff.mpr (au_criterion.mpr
    ⟨o,f,_,_,_,rw_across d.flip di ho hf w,?_,?_⟩)
  · intro x y z
    obtain ⟨p,hp⟩ := d.left x
    obtain ⟨q,hq⟩ := d.left y
    obtain ⟨r,hr⟩ := d.left z
    exact (k hp hq hr).trans ((u p q r).trans (un_compact d di ho hp hq hr).symm)
  intro x y z
  obtain ⟨p,hp⟩ := d.left x
  obtain ⟨q,hq⟩ := d.left y
  obtain ⟨r,hr⟩ := d.left z
  exact (l hp hq hr).trans ((v p q r).trans (un_partner d di ho hp hq hr).symm)

/-- A bridge to occupied rows identifies exactly the names with equal rows. -/
theorem hs_row_names (d : Bridge Q W F) (sep : ∀ a b, SameRow W a b → a=b)
    {x y : X} {a b : Y} (p : F x a) (q : F y b) : SameRow Q x y ↔ a=b := by
  refine ⟨fun r => sep a b ((ir_push_row d p q).mp r),?_⟩
  rintro rfl
  exact (ir_push_row d p q).mpr (fun _ => Iff.rfl)

/-- Construct the occupied rows from the frame already supplied by
    the literal sentence. There is no choice of representatives. -/
theorem hs_occupied (s : rax_solution Q e K L) (pin : DistinctAxis Q e) :
    ∃ (Y : Type) (W : Y → Y → Prop) (F : X → Y → Prop) (i : Y) (U V : Y → Y → Y → Prop),
      Bridge Q W F ∧ F e i ∧ (∀ a b, SameRow W a b → a=b) ∧
      ir_carry F K U ∧ ir_carry F L V ∧ rax_solution W i U V := by
  obtain ⟨_,_,_,fr,_⟩ := sgl_literal.mp (hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩)
  obtain ⟨o,f,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨Y,W,F,d,sep⟩ := rw_construct w.1 (rw_index_of_frame fr)
  obtain ⟨i,di⟩ := d.left e
  obtain ⟨a,ho⟩ := d.left o
  obtain ⟨b,hf⟩ := d.left f
  exact ⟨Y,W,F,i,ac_compact W i a,ac_partner W i a,d,di,sep,
    fun {x y z _ _ _} p q r => (k x y z).trans (un_compact d di ho p q r),
    fun {x y z _ _ _} p q r => (l x y z).trans (un_partner d di ho p q r),
    rax_solution_iff.mpr (au_criterion.mpr
      ⟨a,b,_,_,_,rw_across d di ho hf w,fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩)⟩

variable {Z : Type} {R : Z → Z → Prop} {G : X → Z → Prop} {j : Z}
variable {A B : Z → Z → Z → Prop}

/-- The correspondence induced by the original names is a bijection.
    Any single-valued correspondence respecting those names has exactly
    its graph. No equality of types or of predicates is required. -/
theorem hs_rows_unique
    (d : Bridge Q W F) (di : F e i) (sep : ∀ a b, SameRow W a b → a=b)
    (k : ir_carry F K U) (l : ir_carry F L V)
    (c : Bridge Q R G) (cj : G e j) (one : ∀ a b, SameRow R a b → a=b)
    (u : ir_carry G K A) (v : ir_carry G L B) :
    ∃ H : Y → Z → Prop, Bridge W R H ∧ H i j ∧
      (∀ {a b b'}, H a b → H a b' → b=b') ∧ (∀ {a a' b}, H a b → H a' b → a=a') ∧
      ir_carry H U A ∧ ir_carry H V B ∧ (∀ {x a b}, F x a → G x b → H a b) ∧
      ∀ T : Y → Z → Prop, (∀ {x a b}, F x a → G x b → T a b) →
        (∀ {a b b'}, T a b → T a b' → b=b') → ∀ a b, T a b ↔ H a b := by
  let H (a : Y) (b : Z) := ∃ x, F x a ∧ G x b
  have left (a) : ∃ b, H a b := by
    obtain ⟨x,p⟩ := d.right a
    obtain ⟨b,q⟩ := c.left x
    exact ⟨b,x,p,q⟩
  refine ⟨H,⟨left,?_,?_⟩,⟨e,di,cj⟩,?_,?_,?_,?_,fun p q => ⟨_,p,q⟩,?_⟩
  · intro b
    obtain ⟨x,q⟩ := c.right b
    obtain ⟨a,p⟩ := d.left x
    exact ⟨a,x,p,q⟩
  · rintro _ _ _ _ ⟨_,p,q⟩ ⟨_,r,t⟩
    exact (d.edge p r).symm.trans (c.edge q t)
  · rintro _ _ _ ⟨_,p,q⟩ ⟨_,r,t⟩
    exact (hs_row_names c one q t).mp ((hs_row_names d sep p r).mpr rfl)
  · rintro _ _ _ ⟨_,p,q⟩ ⟨_,r,t⟩
    exact (hs_row_names d sep p r).mp ((hs_row_names c one q t).mpr rfl)
  · rintro _ _ _ _ _ _ ⟨_,p,q⟩ ⟨_,r,t⟩ ⟨_,m,n⟩
    exact (k p r m).symm.trans (u q t n)
  · rintro _ _ _ _ _ _ ⟨_,p,q⟩ ⟨_,r,t⟩ ⟨_,m,n⟩
    exact (l p r m).symm.trans (v q t n)
  intro T respect single a b
  constructor
  · intro h
    obtain ⟨b',x,p,q⟩ := left a
    exact single (respect p q) h ▸ (show H a b' from ⟨x,p,q⟩)
  rintro ⟨_,p,q⟩
  exact respect p q

#print axioms hs_occupied
#print axioms hs_rows_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
