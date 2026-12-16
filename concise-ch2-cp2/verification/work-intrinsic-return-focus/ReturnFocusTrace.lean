import ReturnResidualSolution
import ReturnResidualModels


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

/-- Read two arrows by sending each common neighbor to a point
    in its own direction. -/
def fc_link (Q : X → X → Prop) (e a x y : X) :=
  Aligned Q x y ∧
    ∀ t, Q e t → Q x t → ∃ w, Aligned Q t w ∧ Q a w ∧ Q y w

/-- Two successive comparisons suffice even when x lies in
    the direction of e and there is no direct common neighbor. -/
def fc_trace (Q : X → X → Prop) (e a x y : X) :=
  (Origin Q x → Origin Q y) ∧ fc_link Q e a x y ∧
    ∀ u, (∃ t, Q e t ∧ Q u t) → ∃ v, fc_link Q e a u v ∧ fc_link Q u v x y

theorem fc_link_of (m : sc_pair Q M N) (ea : M e a) (xy : M x y) : fc_link Q e a x y := by
  refine ⟨m.1.aligned xy,?_⟩
  intro t et xt
  obtain ⟨w,tw⟩ := m.2.1.1 t
  exact ⟨w,m.2.1.aligned tw,(m.2.2 ea tw).mp et,(m.2.2 xy tw).mp xt⟩

theorem fc_trace_of (m : sc_pair Q M N) (ea : M e a) (xy : M x y) :
    fc_trace Q e a x y := by
  refine ⟨(sc_origin m xy).mp,fc_link_of m ea xy,?_⟩
  intro u _
  obtain ⟨v,uv⟩ := m.1.1 u
  exact ⟨v,fc_link_of m ea uv,fc_link_of m uv xy⟩

theorem fc_link_unique (sym : ∀ x y, Q x y → Q y x)
    (m : sc_pair Q M N) (ea : M e a) (row : SameRow Q b a)
    (xz : M x z) (h : fc_link Q e b x y) (share : ∃ t, Q e t ∧ Q x t) :
    SameRow Q y z := by
  obtain ⟨t,et,xt⟩ := share
  obtain ⟨w,tw,bw,yw⟩ := h.2 t et xt
  obtain ⟨u,tu⟩ := m.2.1.1 t
  have wu := ge_touch ((m.2.1.2.2 tu w).mp (total_aligned_flip tw))
    (sym _ _ ((row w).mp bw)) (sym _ _ ((m.2.2 ea tu).mp et))
  exact ge_touch ((m.1.2.2 xz y).mp (total_aligned_flip h.1)) yw
    (sym _ _ ((wu z).mpr (sym _ _ ((m.2.2 xz tu).mp xt))))

theorem fc_trace_unique (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o)
    (ne : ¬ Origin Q e) (off : ¬ Aligned Q e f)
    (cover : ∀ a, Radial Q e a → a=o ∨ ∃ M N, sc_pair Q M N ∧ M e a) (m : sc_pair Q M N)
    (ea : M e a) (xz : M x z) (h : fc_trace Q e a x y) : SameRow Q y z := by
  have al := (m.1.2.2 xz y).mp (total_aligned_flip h.2.1.1)
  obtain ⟨w,rw,row⟩ := al
  rcases rw with rfl|dis
  · exact row
  have block (same : SameRow Q y z) (nz : ¬ Origin Q z) : False :=
    nz (fun t zt => dis ⟨t,(same t).mpr zt,(row t).mpr zt⟩)
  have rx : Radial Q e x := by
    right
    rintro ⟨t,et,xt⟩
    exact block (fc_link_unique sym m ea (fun _ => Iff.rfl) xz h.2.1 ⟨t,et,xt⟩)
      (fun oz => (sc_origin m xz).mpr oz t xt)
  rcases cover x rx with eq|⟨P,R,p,ex⟩
  · subst x
    exact fun t => ⟨fun yt => (h.1 zero t yt).elim,fun zt => ((sc_origin m xz).mp zero t zt).elim⟩
  apply False.elim
  apply off
  refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
  intro ef
  obtain ⟨v,hv,hy⟩ := h.2.2 f ef
  obtain ⟨u,fu⟩ := m.1.1 f
  have vu := fc_link_unique sym m ea (fun _ => Iff.rfl) fu hv ef
  apply off
  apply total_aligned_flip
  apply (p.1.2.2 ex f).mpr
  refine ⟨x,.inr ?_,fun _ => Iff.rfl⟩
  intro fx
  exact block (fc_link_unique sym m fu vu xz hy fx)
    (fun oz => ne ((sc_origin p ex).mpr ((sc_origin m xz).mpr oz)))

#print axioms fc_link
#print axioms fc_trace
#print axioms fc_link_of
#print axioms fc_trace_of
#print axioms fc_link_unique
#print axioms fc_trace_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
