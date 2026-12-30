import FoldRetention

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

/-- An exact symmetry can be read off the comparison table itself.
    The unit is the unique output of its only constant row. A paired
    neighbour is exchanged precisely on a diagonal unit reading.
    This example also passes the finite expansion test. -/
theorem hs_retention_example :
    ∃ (Y : Type) (F : Y → Y → Y) (g : Y → Y) (o e : Y),
      let U := fun x y z => F x y = z
      o≠e ∧ (∀ x y, F x y = F y x) ∧
      (∀ x z, ConstantRow U x z ↔ x=o ∧ z=e) ∧ Origin (Links U) o ∧
      (∃ x, Links U e x ∧ e≠x) ∧
      (∀ x y, SameRow (Links U) x y → x=y) ∧
      (∀ x y, g x=y ↔ ((x=o ∨ ¬ U x x e) ∧ x=y) ∨ (U x x e ∧ Links U x y)) ∧
      (∃ x, g x≠x) ∧ (∀ x, g (g x)=x) ∧ g o=o ∧ g e=e ∧
      (∀ x y, F (g x) (g y)=F x y) ∧ (∀ x y, g (F x y)=F x y) ∧
      Expands U U ∧ ¬ Concise.ContactInput.datum (Links U) ∧ ¬ WholeComparison U := by
  let Y := Option (Nat × Bool)
  let o : Y := none
  let e : Y := some (1,false)
  let A : Y → Y := fun x => x.map (fun p => (p.1,!p.2))
  let B : Y → Y := fun x => some ((x.getD (0,false)).1.succ,false)
  let rank : Y → Nat := fun x => (x.getD (0,false)).1
  let F (x y : Y) := if x=y then B x else if A x=y then o else e
  let U := fun x y z => F x y = z
  let g (x : Y) := if B x=e then A x else x
  have nonempty (p : Nat × Bool) : some p≠o := by
    intro h
    change some p = none at h
    cases h
  have oe : o≠e := Ne.symm (nonempty (1,false))
  have aa (x : Y) : A (A x)=x := by
    rcases x with _|⟨n,b⟩
    · rfl
    cases b <;> rfl
  have ba (x : Y) : B (A x)=B x := by
    rcases x with _|⟨n,b⟩ <;> rfl
  have bo (x : Y) : B x≠o := nonempty ((rank x).succ,false)
  have live (x : Y) (hx : x≠o) : A x≠x := by
    rcases x with _|⟨n,b⟩
    · exact (hx rfl).elim
    cases b <;> intro h <;> cases h
  have diag (x : Y) : F x x=B x := if_pos rfl
  have blank (x : Y) : F o x=e := by
    by_cases h : o=x
    · subst x
      exact diag o
    exact (if_neg h).trans (if_neg h)
  have mate (x y : Y) : F x y=o ↔ x≠o ∧ A x=y := by
    by_cases h : x=y
    · subst y
      exact ⟨fun k => (bo x ((diag x).symm.trans k)).elim,fun v => (live x v.1 v.2).elim⟩
    have off : F x y=(if A x=y then o else e) := if_neg h
    by_cases m : A x=y
    · refine ⟨fun _ => ⟨?_,m⟩,fun _ => off.trans (if_pos m)⟩
      intro k
      subst x
      exact h m
    exact ⟨fun k => (oe (k.symm.trans (off.trans (if_neg m)))).elim,fun v => (m v.2).elim⟩
  have sym (x y : Y) : F x y=F y x := by
    by_cases h : x=y
    · subst y; rfl
    have back : A y=x → A x=y := fun h => (congrArg A h).symm.trans (aa y)
    have off : F x y=(if A x=y then o else e) := if_neg h
    have rev : F y x=(if A y=x then o else e) := if_neg (Ne.symm h)
    by_cases k : A x=y
    · have l : A y=x := (congrArg A k).symm.trans (aa x)
      exact (off.trans (if_pos k)).trans (rev.trans (if_pos l)).symm
    exact (off.trans (if_neg k)).trans (rev.trans (if_neg (fun l => k (back l)))).symm
  have row (x z : Y) : ConstantRow U x z ↔ x=o ∧ z=e := by
    constructor
    · intro c
      have ze : z=e := (Eq.symm (c o)).trans ((sym x o).trans (blank x))
      refine ⟨?_,ze⟩
      by_cases h : x=o
      · exact h
      exact (oe (((mate x (A x)).mpr ⟨h,rfl⟩).symm.trans ((c (A x)).trans ze))).elim
    rintro ⟨xo,ze⟩
    subst x
    subst z
    exact blank
  have hit (x y : Y) : Links U x y ↔ x≠o ∧ A x=y := by
    constructor
    · rintro (⟨z,w,h,k⟩|⟨z,w,h,k⟩)
      · exact (mate x y).mp (Eq.trans h ((row z w).mp k).1)
      exact (mate x y).mp ((sym x y).trans (Eq.trans h ((row z w).mp k).1))
    intro m
    exact .inl ⟨o,e,(mate x y).mpr m,blank⟩
  have edge (x : Y) (h : x≠o) : Links U x (A x) := (hit _ _).mpr ⟨h,rfl⟩
  have one (x y t : Y) (a : Links U x t) (b : Links U y t) : x=y :=
    ((hit t x).mp (links_swap a)).2.symm.trans ((hit t y).mp (links_swap b)).2
  have same (x y : Y) (s : SameRow (Links U) x y) : x=y := by
    by_cases h : x=o
    · by_cases k : y=o
      · exact h.trans k.symm
      exact one x y _ ((s _).mpr (edge y k)) (edge y k)
    exact one x y _ (edge x h) ((s _).mp (edge x h))
  have atUnit (x : Y) (h : B x=e) : g x=A x := if_pos h
  have away (x : Y) (h : B x≠e) : g x=x := if_neg h
  have rule (x y : Y) :
      g x=y ↔ ((x=o ∨ ¬ U x x e) ∧ x=y) ∨ (U x x e ∧ Links U x y) := by
    by_cases h : B x=e
    · have k : U x x e := (diag x).trans h
      constructor
      · intro gy
        have ay := (atUnit x h).symm.trans gy
        by_cases d : x=o
        · subst x; exact .inl ⟨.inl rfl,ay⟩
        exact .inr ⟨k,(hit x y).mpr ⟨d,ay⟩⟩
      rintro (⟨d|n,xy⟩|⟨_,link⟩)
      · exact (congrArg g d).trans ((atUnit o rfl).trans (d.symm.trans xy))
      · exact (n k).elim
      exact (atUnit x h).trans ((hit x y).mp link).2
    have k : ¬ U x x e := fun v => h ((diag x).symm.trans v)
    refine ⟨fun gy => .inl ⟨.inr k,(away x h).symm.trans gy⟩,?_⟩
    rintro (⟨_,xy⟩|⟨v,_⟩)
    · exact (away x h).trans xy
    exact (k v).elim
  have gg (x : Y) : g (g x)=x := by
    by_cases h : B x=e
    · exact (congrArg g (atUnit x h)).trans ((atUnit (A x) ((ba x).trans h)).trans (aa x))
    exact (congrArg g (away x h)).trans (away x h)
  have comm (x : Y) : A (g x)=g (A x) := by
    by_cases h : B x=e
    · exact (congrArg A (atUnit x h)).trans (atUnit (A x) ((ba x).trans h)).symm
    exact (congrArg A (away x h)).trans (away (A x) (fun v => h ((ba x).symm.trans v))).symm
  have inj {x y : Y} (h : g x=g y) : x=y :=
    (gg x).symm.trans ((congrArg g h).trans (gg y))
  have exactRead (x y : Y) : F (g x) (g y)=F x y := by
    by_cases h : x=y
    · subst y
      apply (diag (g x)).trans
      apply Eq.trans _ (diag x).symm
      by_cases b : B x=e
      · exact (congrArg B (atUnit x b)).trans (ba x)
      exact congrArg B (away x b)
    have gh : g x≠g y := fun t => h (inj t)
    have off : F x y=(if A x=y then o else e) := if_neg h
    have other : F (g x) (g y)=(if A (g x)=g y then o else e) := if_neg gh
    by_cases k : A x=y
    · have mk := (comm x).trans (congrArg g k)
      exact (other.trans (if_pos mk)).trans (off.trans (if_pos k)).symm
    have mk : A (g x)≠g y := fun t => k (inj ((comm x).symm.trans t))
    exact (other.trans (if_neg mk)).trans (off.trans (if_neg k)).symm
  have go : g o=o := atUnit o rfl
  have ge : g e=e := away e (fun h => Nat.not_succ_le_self 1 (Nat.le_of_eq (congrArg rank h)))
  have fixes (x y : Y) : g (F x y)=F x y := by
    by_cases h : x=y
    · subst y
      have a : B (B x)≠e := by
        intro k
        have j := congrArg rank k
        change Nat.succ (Nat.succ (rank x)) = Nat.succ 0 at j
        have t := Nat.succ.inj j
        cases t
      exact (congrArg g (diag x)).trans ((away (B x) a).trans (diag x).symm)
    have off : F x y=(if A x=y then o else e) := if_neg h
    by_cases k : A x=y
    · have r := off.trans (if_pos k)
      exact (congrArg g r).trans (go.trans r.symm)
    have r := off.trans (if_neg k)
    exact (congrArg g r).trans (ge.trans r.symm)
  have up (x : Y) : rank x < rank (F x x) := by
    rw [diag x]
    exact Nat.lt_succ_self _
  refine ⟨Y,F,g,o,e,oe,sym,row,fun y h => ((hit o y).mp h).1 rfl,
    ⟨A e,edge e (Ne.symm oe),Ne.symm (live e (Ne.symm oe))⟩,same,rule,
    ⟨some (0,false),?_⟩,gg,go,ge,exactRead,fixes,hs_retention_expands F rank up,
    hs_retention_matching one⟩
  intro h
  exact live (some (0,false)) (nonempty (0,false))
    ((atUnit (some (0,false)) rfl).symm.trans h)

#print axioms hs_retention_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
