import ReturnEdgePairs
import ReturnEdgeLayers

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


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- Only a positive incidence at the transported mark is given.
    Its value must be the image of the original answer, so the
    entire transported square is recovered. -/
theorem er_diagram (g : lm_base Q e o) (h : er_guard Q e)
    (_ra : Radial Q e a) (rb : Radial Q e b) (c : er_match Q e a b) :
    ∃ H J A B t w v, sc_pair Q H J ∧ sc_pair Q A B ∧ A e b ∧ A a v ∧
      H e t ∧ H t a ∧ H b w ∧ H w v := by
  obtain ⟨F,W,M,N,A,B,k,j,u,v,r,m,d,eb,p,eu,su,uk,bv,kj,vj⟩ := c
  obtain ⟨rfl,_⟩ := er_pin r p su uk
  obtain ⟨S,run,eq⟩ := er_run g r
  have ea := (er_motion r m).1.2.2 eu e |>.mp ⟨e,.inl rfl,fun _ => Iff.rfl⟩
  obtain ⟨H,J,mh,_,sq⟩ := er_square g (er_direction g h) run ((eq _).mp su)
    (fun z => z k uk) ea M N m
  obtain ⟨t,et,tu⟩ := (sq _ _).mp eu
  obtain ⟨w,bw,wv⟩ := (sq _ _).mp bv
  obtain ⟨z,uz⟩ := d.1.1 u
  have zv := er_project g ((d.1.2.2 uz e).mp ea)
    (((er_motion r m).1.2.2 bv e).mp ⟨b,rb,fun _ => Iff.rfl⟩)
    ((d.2.2 uz kj).mp uk) vj
  exact ⟨H,J,A,B,t,w,v,mh,d,eb,zv ▸ uz,et,tu,bw,wv⟩

theorem er_squares (g : lm_base Q e o) (h : er_guard Q e) (p : er_pairs Q e o) :
    rb_square Q e o :=
  fun a b ra rb => (p a b ra rb).imp id (fun u => u.imp id (er_diagram g h ra rb))

theorem er_local (g : lm_base Q e o) (h : er_guard Q e) (p : er_pairs Q e o) :
    rb_local Q e o := by
  have angles (x : X) := (er_layers g (er_direction g h) x).1
  obtain ⟨_,step⟩ := g.2.2.1
  have s := sx_graph g.1 g.2.1 (tr_live g.1 g.2.1 step)
  have ax := lm_axes g
  intro a b ra rb
  rcases er_squares g h p a b ra rb with eq|eq|⟨H,J,A,B,t,w,v,m,d,eb,av,et,ta,bw,wv⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  refine .inr (.inr ⟨H,J,A,B,sx_next Q (sx_quiet Q e),v,m,d,eb,av,?_,
    (angles a).mpr ⟨_,ra,fun _ => Iff.rfl⟩,?_⟩)
  · intro P first next
    exact next _ _ _ _ _ (first _ _ et bw) ta wv
  intro x hit
  rcases ax.1 _ ((aligned_change s _ _).mp ((angles x).mp hit)) with eq|px
  · subst x
    exact zero_axis g.2.1
  have pa : Partner (sx_edges Q e o) e a := ⟨_,_,sc_link g.1 s (sc_double m),t,et,ta⟩
  exact (s.radial _ _).mpr (ax.2 _ _ pa px)

theorem er_recover (g : lm_base Q e o) (h : er_guard Q e) (p : er_pairs Q e o) :
    lm_law Q e o := by
  obtain ⟨_,step⟩ := g.2.2.1
  have turn := g.2.2.2.1
  have ret : sx_return Q e := ⟨_,sc_layer (sc_twice Q e),er_back g,er_direction g h⟩
  have old := tr_previous g.1 g.2.1 step turn (lm_axes g) ret
  exact lm_marked.mpr (rb_solve g.1 g.2.1 (tr_live g.1 g.2.1 step) old turn
    (tr_resolve g.1 g.2.1 step) (er_local g h p))

#print axioms er_diagram
#print axioms er_squares
#print axioms er_local
#print axioms er_recover
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
