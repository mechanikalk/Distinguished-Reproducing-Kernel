import ReleaseReturn
import BoundSearch

/-! The distinction between a generated threshold and an arbitrary square
    is already visible on the diagonal. For a fixed threshold, crossing
    on all paths at one time is equivalent to a single bounding mark. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {K : X → X → X → Prop} {e f o x : X}

/-- The time may depend on x, but must work for every inhabited start
    and every update admitting all the agreed diagonal outputs. -/
def CrossesAt (K : X → X → X → Prop) (e f x : X) :=
  ∃ n : Nat, ∀ A : Nat → X → Prop, (∃ a, A 0 a) →
    (∀ j a b, A j a → (∀ L, FullReply K L → L a a b) → A (j+1) b) →
    ∃ y, A n y ∧ NormLess (Links K) e x y ∧ SquareValue (Links K) e f y

/-- The constant sequence of all marks is itself an admissible path.
    Conversely a path crossing any upper mark of x also crosses x. -/
theorem threshold_iff_mark (r : ReturnsAt K e f o) :
    CrossesAt K e f x ↔ ∃ m, Mark (Links K) e m ∧ NormBelow (Links K) e f x m := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  constructor
  · rintro ⟨_,cross⟩
    have step (a b : X) (ma : Mark (Links K) e a)
        (out : ∀ L, FullReply K L → L a a b) : Mark (Links K) e b := by
      obtain ⟨w,d,mw,_⟩ := Growth.bound p anc ab ma
      have k := (ag a a w).mpr d
      have full := datum_full r.datum
      obtain ⟨L,l,_⟩ := MatchesAll.member full k
      have v := (MatchesAll.same full l a a b).mpr (out L l)
      exact datum_functional r.datum a a w b k v ▸ mw
    obtain ⟨y,my,xy,_⟩ := cross (fun _ => Mark (Links K) e)
      ⟨o,Mark.zero p.origin⟩ (fun _ => step)
    exact ⟨y,my,(norm_test p anc _ _).mp xy.1⟩
  rintro ⟨_,m,xm⟩
  obtain ⟨n,cross⟩ := crosses r m
  refine ⟨n,?_⟩
  intro A start step
  obtain ⟨y,ay,my,sy⟩ := cross A start step
  exact ⟨y,ay,norm_strict_right p anc xm my,sy⟩

/-- Under repeatability one visible crossing from the origin suffices
    for a uniform crossing from every starting point. -/
theorem threshold_iff_stage (law : Repeat.Law K e f o) :
    CrossesAt K e f x ↔ ∃ n y, Growth.Stage K n y ∧ NormLess (Links K) e x y := by
  have r := ((Repeat.criterion K).mp law).1
  obtain ⟨p,anc,_,_⟩ := geometry r
  constructor
  · rintro ⟨n,cross⟩
    obtain ⟨a,_,k,_⟩ := rises r o
    have full := datum_full r.datum
    obtain ⟨L,l,_⟩ := MatchesAll.member full k
    obtain ⟨y,sy,lt,_⟩ := cross (Growth.Stage K) ⟨o,p.origin⟩
      (fun _ u v su out => Or.inr ⟨u,u,su,su,(MatchesAll.same full l u u v).mpr (out L l)⟩)
    exact ⟨n,y,sy,lt⟩
  rintro ⟨n,y,sy,lt⟩
  obtain ⟨_,_,bound⟩ := Growth.stage_bound law n
  exact (threshold_iff_mark r).mpr ⟨y,(bound y sy).1,(norm_test p anc _ _).mp lt.1⟩

theorem threshold_not_not (law : Repeat.Law K e f o) (sx : SquareValue (Links K) e f x) :
    ¬ ¬ CrossesAt K e f x :=
  fun never => bound_mark law sx fun b =>
    never ((threshold_iff_mark ((Repeat.criterion K).mp law).1).mpr b)

theorem threshold_iff_search (law : Repeat.Law K e f o) :
    (∀ x, SquareValue (Links K) e f x → CrossesAt K e f x) ↔
    ∀ bits : Nat → Bool, (∀ n, bits n=false) ∨ ∃ n, bits n=true := by
  have r := ((Repeat.criterion K).mp law).1
  exact Iff.trans ⟨fun h x sx => (threshold_iff_mark r).mp (h x sx),
    fun h x sx => (threshold_iff_mark r).mpr (h x sx)⟩ (bound_iff_search law)

#print axioms CrossesAt
#print axioms threshold_iff_mark
#print axioms threshold_iff_stage
#print axioms threshold_not_not
#print axioms threshold_iff_search
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
