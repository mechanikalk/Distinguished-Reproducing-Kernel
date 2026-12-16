import EdgeEntry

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

namespace Common
open EdgeTest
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

def Shows (K : X → X → X → Prop) (e o v : X) :=
  ∃ U, (Script (Links K) e U ∧ Basis.Live (Links K) e U) ∧
    (∃ a b, Left K e U o e a ∧ Partner K e b ∧ Links K a b) ∧
    ∀ a b, Left K e U o e a → Partner K e b → Links K a b → a=v ∨ b=v ∨ v=o

/- One point stream is enough. It need not supply the images of its points.
   A point already aligned to e has to be reported in place. -/
def Reporting (K : X → X → X → Prop) (e o : X) :=
  ∀ x, ∃ v D, Transport K D ∧ D x v ∧ (Aligned (Links K) e x → v=x) ∧ Shows K e o v

theorem at_axis (h : Reporting K e o) (a : Aligned (Links K) e x) : Shows K e o x := by
  obtain ⟨v,_,_,_,r,s⟩ := h x
  exact r a ▸ s

theorem at_orbit (tr : (Script (Links K) e U ∧ Basis.Live (Links K) e U)) (l : Left K e U o e a) :
    Partner K e a := by
  obtain ⟨u,zero,_⟩ := script_seed tr.1
  obtain ⟨M,N,g,m⟩ := l u (.zero zero)
  exact ⟨M,N,g.1,m⟩

theorem shown_axis (h : Shows K e o v) : v=o ∨ Partner K e v := by
  obtain ⟨U,tr,⟨a,b,l,p,q⟩,test⟩ := h
  rcases test a b l p q with r|r|r
  · exact .inr (r ▸ at_orbit tr l)
  · exact .inr (r ▸ p)
  exact .inl r

theorem single_zero (h : Reporting K e o) (z : Origin (Links K) x) : x=o := by
  obtain ⟨_,_,⟨a,b,l,m,q⟩,test⟩ := at_axis h ⟨x,zero_axis z,fun _ => Iff.rfl⟩
  rcases test a b l m q with r|r|r
  · exact (z b (r ▸ q)).elim
  · exact (z a (links_swap (r ▸ q))).elim
  exact r


theorem support (p : Reporting K e o) :
    Origin (Links K) o ∧ Contrast K ∧ AxisCover K e o ∧ Orient K e ∧ ¬ Origin (Links K) e := by
  obtain ⟨_,_,_,_,_,_,⟨sc,_⟩,_⟩ := p e
  obtain ⟨x,z,i,j,ri,_,ij⟩ := script_seed sc
  have ho : Origin (Links K) o := single_zero p z ▸ z
  have cov : AxisCover K e o := fun _ a => shown_axis (at_axis p a)
  refine ⟨ho,⟨⟨_,_,ij⟩,fun all => z x (all x x)⟩,cov,?_,?_⟩
  · intro w
    obtain ⟨v,D,t,m,_,pr⟩ := p w
    refine ⟨v,⟨D,t,m⟩,?_⟩
    rcases shown_axis pr with u|u
    · subst v
      exact ⟨o,zero_axis ho,fun _ => Iff.rfl⟩
    exact u.aligned
  intro ze
  rcases cov i ⟨_,ri,fun _ => Iff.rfl⟩ with rfl|⟨_,_,m,ei⟩
  · exact ho j ij
  exact ((m.zero ei).mp ze) j ij

theorem row_cases (p : Reporting K e o) (x : X) :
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
  exact .inl ((g.origin m).mpr (h.symm ▸ (support p).1))

#print axioms Shows
#print axioms Reporting
#print axioms at_axis
#print axioms at_orbit
#print axioms shown_axis
#print axioms single_zero
#print axioms support
#print axioms row_cases

end Common
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
