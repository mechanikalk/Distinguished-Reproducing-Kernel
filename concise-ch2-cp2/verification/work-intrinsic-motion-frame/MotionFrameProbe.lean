import PairedRecoverEntry


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

/-- A probe of each aligned point is reached in two steps of the
    same motion. Only at the starting mark is a change of name required.
    No geometric status for o is assumed. -/
def mf_contacts (K : X → X → X → Prop) (e o : X) :=
  ∀ x, Aligned (Links K) e x →
    (x=o ∧ x≠e) ∨
    ∃ M N z t, LinkedPair K M N ∧ M e z ∧ M z t ∧ Links K x t ∧
      (x=e → z≠t) ∧ ∀ y, Aligned (Links K) e y → Links K y t → y=x

theorem mf_probe (h : mf_contacts K e o) :
    ∃ t, Partner K e t ∧ Links K e t ∧
      (∀ y, Aligned (Links K) e y → Links K y t → y=e) ∧ ¬ RowStill K e := by
  obtain ⟨M,N,z,t,m,ez,zt,et,move,only⟩ :=
    (h e (pair_self K e).aligned).resolve_left (fun g => g.2 rfl)
  have p : Partner K e z := ⟨_,_,m,ez⟩
  have q : Partner K e t := pair_then p ⟨_,_,m,zt⟩
  refine ⟨t,q,et,only,?_⟩
  intro stuck
  have ze := only z p.aligned ((stuck z p t).mp et)
  have te := only t q.aligned ((stuck t q t).mp et)
  exact move rfl (ze.trans te.symm)

theorem mf_coverage (h : mf_contacts K e o) : AxisCover K e o := by
  obtain ⟨u,pu,eu,_⟩ := mf_probe h
  intro x ax
  rcases h x ax with g|⟨M,N,z,t,m,ez,zt,_,_,only⟩
  · exact .inl g.1
  obtain ⟨v,uv⟩ := m.2.1.1 u
  obtain ⟨w,vw⟩ := m.2.1.1 v
  have pw := pair_then (pair_then pu ⟨_,_,m.swap,uv⟩) ⟨_,_,m.swap,vw⟩
  have tw := (m.link zt vw).mp ((m.link ez uv).mp eu)
  exact .inr (only w pw.aligned (links_swap tw) ▸ pw)

theorem mf_contrast (h : mf_contacts K e o) : Contrast K := by
  obtain ⟨t,_,hit,_,moves⟩ := mf_probe h
  exact ⟨⟨_,_,hit⟩,fun all => moves (fun _ _ _ => ⟨fun _ => all _ _,fun _ => all _ _⟩)⟩

/-- Local reflection at a single incident pair forces motion on f.
    If f were still, all partners of e would hit its distinguishing probe. -/
theorem mf_transverse (h : mf_contacts K e o) (loc : LocalEdges K e f) :
    ¬ RowStill K f := by
  obtain ⟨t,_,et,only,moves⟩ := mf_probe h
  obtain ⟨y,_,ty,_⟩ := loc t e (links_swap et)
  have yf := (mark_test ty).1.mp (links_swap et)
  intro fixed
  apply moves
  rintro u ⟨M,N,m,eu⟩
  obtain ⟨v,fv⟩ := m.1.1 f
  have yv := links_swap ((fixed v ⟨_,_,m,fv⟩ y).mp (links_swap yf))
  have tu := (ty M N u v m eu fv).1.mpr yv
  have eq := only u (Partner.aligned ⟨_,_,m,eu⟩) (links_swap tu)
  subst u
  exact fun _ => Iff.rfl

#print axioms mf_contacts
#print axioms mf_probe
#print axioms mf_coverage
#print axioms mf_contrast
#print axioms mf_transverse
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
