import BranchNormal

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

/-- Compare the unmodified tables first. The unit selects the order.
    Fixing the second argument t of L forces the opposite column on K.
    Demand agreement for every test x, including silent rows. -/
theorem branch_faces (w : rw_marked Q e o f M D P) (ee : Q e e)
    (sol : rax_solution Q e K L)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ x y, Q x y ↔ Links L x y) ∧
    (∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links L x t ↔ Links K x u) ∧
    (∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) ∧
    (∀ x y, ReadThrough Q (Links K) (Links K) x y ↔ Q x y) := by
  obtain ⟨back,flip⟩ := (au_pair w k l).resolve_left
    (fun h => (hs_face_order sol).1 ((h.1 e e).mp ee))
  have g := an_group w
  have move {t u : X} (tu : IntrinsicSum Q t u o) (x : X) : Q x t ↔ Links K x u := by
    constructor
    · exact fun h => (flip _ _).mp ⟨t,an_swap w tu,h⟩
    intro xu
    obtain ⟨v,uv,xv⟩ := (flip _ _).mpr xu
    exact (rw_column w.1 (g.cancel uv (an_swap w tu) am_refl)).mp xv
  have both (x u : X) : Links K x u ↔ Links K u x :=
    ⟨fun h => (flip _ _).mp (hs_flip_symm w _ _ ((flip _ _).mpr h)),
     fun h => (flip _ _).mp (hs_flip_symm w _ _ ((flip _ _).mpr h))⟩
  have col (t u : X) : IntrinsicSum Q t u o ↔ ∀ x, Links L x t ↔ Links K x u := by
    constructor
    · exact fun tu x => (back x t).symm.trans (move tu x)
    intro same
    obtain ⟨v,vu,_⟩ := g.inverse u
    have vt : SameRow Q v t := fun x =>
      ⟨fun h => w.1 _ _ ((back _ _).mpr ((same x).mpr
        ((move (an_swap w vu) x).mp (w.1 _ _ h)))),
       fun h => w.1 _ _ ((move (an_swap w vu) x).mpr
        ((same x).mp ((back _ _).mp (w.1 _ _ h))))⟩
    exact (ag_rows w vt am_refl am_refl).mp (an_swap w vu)
  have row (t u : X) : IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x := by
    constructor
    · intro tu x
      exact (both t x).trans ((move (an_swap w tu) x).symm.trans
        ⟨w.1 _ _,w.1 _ _⟩)
    intro matchRow
    exact an_swap w ((col u t).mpr (fun x => (back x u).symm.trans
      (Iff.trans ⟨w.1 x u,w.1 u x⟩ ((matchRow x).symm.trans (both t x)))))
  refine ⟨back,col,row,?_⟩
  intro x y
  constructor
  · rintro ⟨u,h,uy⟩
    exact ((row u x).mp (an_swap w ((row x u).mpr h)) y).mp uy
  intro xy
  obtain ⟨u,xu,ux⟩ := g.inverse x
  exact ⟨u,(row x u).mp xu,((row u x).mp ux y).mpr xy⟩

#print axioms branch_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
