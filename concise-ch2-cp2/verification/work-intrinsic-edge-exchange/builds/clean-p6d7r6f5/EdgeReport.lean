import EdgeInput

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace EdgeTest
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

/- Only a single emitting function is displayed. It must admit an
   image under each symmetry of the three slots taken together. -/
def Movable (K : X → X → X → Prop) (e : X) (U : X → X → Prop) :=
  Script (Links K) e U ∧
  ∃ (Z : Type) (init : Z) (next : Z → Z) (emit : Z → X),
    (∀ z, Radial (Links K) e (emit z)) ∧
    (∀ D, Corresponds D K K → ∃ send : Z → X, ∀ z, D (emit z) (send z)) ∧
    ∀ n, Mark (Links K) e n → ∀ x, U n x ↔
      ∃ z, Projective.RecGraph (Links K) e init (fun _ a b => next a=b) n z ∧ emit z=x

def Report (K : X → X → X → Prop) (e o v : X) :=
  ∃ U, Movable K e U ∧
    (∃ a b, Left K e U o e a ∧ Partner K e b ∧ Links K a b) ∧
    ∀ a b, Left K e U o e a → Partner K e b → Links K a b → a=v ∨ b=v ∨ v=o

/- Move an arbitrary point into a report by a symmetry at fixed labels.
   A point already aligned to e has to be reported in place. -/
def Reports (K : X → X → X → Prop) (e o : X) :=
  ∀ x, ∃ v D, Transport K D ∧ D x v ∧ (Aligned (Links K) e x → v=x) ∧ Report K e o v

theorem in_place (h : Reports K e o) (a : Aligned (Links K) e x) : Report K e o x := by
  obtain ⟨v,_,_,_,r,s⟩ := h x
  exact r a ▸ s

theorem script_seed (tr : Script (Links K) e U) :
    ∃ u, Origin (Links K) u ∧ ∃ i j, Radial (Links K) e i ∧ Radial (Links K) e j ∧ Links K i j := by
  obtain ⟨i,j,s,edge,_⟩ := tr.1
  obtain ⟨_,_,u,zero,_⟩ := (s.2.2 j s.2.1).mp (links_swap edge)
  exact ⟨u,zero,i,j,s.1,s.2.1,edge⟩

theorem orbit_entry (tr : Movable K e U) (l : Left K e U o e a) :
    Partner K e a := by
  obtain ⟨u,zero,_⟩ := script_seed tr.1
  obtain ⟨M,N,g,m⟩ := l u (.zero zero)
  exact ⟨M,N,g.1,m⟩

theorem report_axis (h : Report K e o v) : v=o ∨ Partner K e v := by
  obtain ⟨U,tr,⟨a,b,l,p,q⟩,test⟩ := h
  rcases test a b l p q with r|r|r
  · exact .inr (r ▸ orbit_entry tr l)
  · exact .inr (r ▸ p)
  exact .inl r

theorem zero_only (h : Reports K e o) (z : Origin (Links K) x) : x=o := by
  obtain ⟨_,_,⟨a,b,l,m,q⟩,test⟩ := in_place h ⟨x,zero_axis z,fun _ => Iff.rfl⟩
  rcases test a b l m q with r|r|r
  · exact (z b (r ▸ q)).elim
  · exact (z a (links_swap (r ▸ q))).elim
  exact r


theorem report_facts (p : Reports K e o) :
    Origin (Links K) o ∧ Contrast K ∧ AxisCover K e o ∧ Orient K e ∧ ¬ Origin (Links K) e := by
  obtain ⟨_,_,_,_,_,_,⟨sc,_⟩,_⟩ := p e
  obtain ⟨x,z,i,j,ri,_,ij⟩ := script_seed sc
  have ho : Origin (Links K) o := zero_only p z ▸ z
  have cov : AxisCover K e o := fun _ a => report_axis (in_place p a)
  refine ⟨ho,⟨⟨_,_,ij⟩,fun all => z x (all x x)⟩,cov,?_,?_⟩
  · intro w
    obtain ⟨v,D,t,m,_,pr⟩ := p w
    refine ⟨v,⟨D,t,m⟩,?_⟩
    rcases report_axis pr with u|u
    · subst v
      exact ⟨o,zero_axis ho,fun _ => Iff.rfl⟩
    exact u.aligned
  intro ze
  rcases cov i ⟨_,ri,fun _ => Iff.rfl⟩ with rfl|⟨_,_,m,ei⟩
  · exact ho j ij
  exact ((m.zero ei).mp ze) j ij

theorem visible (p : Reports K e o) (x : X) :
    Origin (Links K) x ∨ ∃ y, Links K x y := by
  obtain ⟨v,_,t,m,_,_,_,⟨a,b,l,k,q⟩,test⟩ := p x
  have g := Transport.links t
  have seen (s : ∃ u, Links K v u) : ∃ y, Links K x y := by
    obtain ⟨u,c⟩ := s
    obtain ⟨_,w⟩ := g.right u
    exact ⟨_,(g.edge m w).mpr c⟩
  rcases test a b l k q with h|h|h
  · exact .inr (seen ⟨b,h ▸ q⟩)
  · exact .inr (seen ⟨a,h ▸ links_swap q⟩)
  exact .inl ((g.origin m).mpr (h.symm ▸ (report_facts p).1))

#print axioms Movable
#print axioms Report
#print axioms Reports
#print axioms in_place
#print axioms script_seed
#print axioms orbit_entry
#print axioms report_axis
#print axioms zero_only
#print axioms report_facts
#print axioms visible

end EdgeTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
