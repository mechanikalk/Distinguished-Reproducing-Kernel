import RangeRead


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release Temperature

open NativeIncidencePlane (Power Numeral)
variable {i j : Nat} {h k l : X}

/-- A point is dominated by an origin-generated label precisely when its
    diagonal lies below a natural mark. This uses no convergence condition. -/
theorem reach_iff (law : ReturnsAt K e f o) (row : K x x d) :
    (∃ n m, Growth.Stage K n m ∧ Precedes K x m) ↔
      (∃ u, Mark (Links K) e u ∧ NormBelow (Links K) e f d u) := by
  obtain ⟨p,anc,_⟩ := Release.geometry law
  constructor
  · rintro ⟨n,m,sm,xm⟩
    obtain ⟨u,_,km,_⟩ := Release.rises law m
    have su : Growth.Stage K (n+1) u := .inr ⟨m,m,sm,sm,km⟩
    obtain ⟨_,_,top⟩ := History.stage_max law (n+1)
    exact ⟨u,(top u su).1,(precedes_iff law row km).mp xm⟩
  rintro ⟨u,mu,du⟩
  obtain ⟨n,cross⟩ := Release.crosses law mu
  have full := datum_full law.datum
  obtain ⟨L,l,_⟩ := MatchesAll.member full (law.1.1 o)
  obtain ⟨m,sm,um,sq⟩ := cross (Growth.Stage K) ⟨o,p.origin⟩
    (fun _ a b sa out => Or.inr ⟨a,a,sa,sa,(MatchesAll.same full l a a b).mpr (out L l)⟩)
  obtain ⟨v,_,km,_⟩ := Release.rises law m
  have dm := norm_trans p anc du ((norm_test p anc _ _).mp um.1)
  have mv := (norm_test p anc _ _).mp (beyond law sq km).1
  exact ⟨n,m,sm,(precedes_iff law row km).mpr (norm_trans p anc dm mv)⟩

/-- Bounding the norm cone by marks supplies a witness for every point. -/
theorem reaches (law : ReturnsAt K e f o)
    (bound : ∀ z, SquareValue (Links K) e f z →
      ∃ m, Mark (Links K) e m ∧ NormBelow (Links K) e f z m) (x : X) :
    ∃ n m, Growth.Stage K n m ∧ Precedes K x m := by
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  exact (reach_iff law row).mpr (bound d (Temperature.diagonal law row).1)

#print axioms reach_iff
#print axioms reaches

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Range
