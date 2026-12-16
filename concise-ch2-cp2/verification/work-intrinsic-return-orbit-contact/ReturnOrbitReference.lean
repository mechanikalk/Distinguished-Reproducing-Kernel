import ReturnOrbitCriteria
import ReturnProbeSeparation


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
/-- A contact witnessed by any simultaneous motion is a contact of
the reference motion at that same label, for any choice of image. -/
theorem oc_share (h : oc_frame Q e o M) (g : sc_pair Q G G)
    (eu : G e u) (hit : Q e u) (xz : G x z) :
    (∃ H y, sc_pair Q H H ∧ H x y ∧ Q x y) ↔ Q x z := by
  refine ⟨?_,fun q => ⟨G,z,g,xz,q⟩⟩
  intro act
  obtain ⟨_,_,turns,b⟩ := oc_source h
  have diag : Q x x ∨ po_flip Q o x x := by
    rcases (pc_any b x).mp act with xx|⟨j,jz,t⟩
    · exact .inl xx
    have eq := ((cf_empty b).2 j).mp jz
    subst j
    exact .inr t
  have sides := pc_sides b turns ⟨G,u,g,eu,hit⟩
  rcases cf_sign b g (pc_involution b g eu hit) with fixed|flip
  · have ee := (fixed eu e).mpr (b.1 _ _ hit)
    have clean := (sides.resolve_right fun r => r.2 e ee).2
    have xx := diag.resolve_right (clean x)
    exact b.1 _ _ ((fixed xz x).mp xx)
  have neg : po_flip Q o e e := ⟨u,flip eu,hit⟩
  have clean := (sides.resolve_left fun r => r.2 e neg).2
  exact (cf_read b (cf_opposite b) (flip xz)).mp (diag.resolve_left (clean x))

/-- One positive comparison anywhere in the table selects the same
motion on every row. No product test or separation is needed. -/
theorem oc_rigid (h : oc_frame Q e o M) (g : sc_pair Q G G)
    (eu : G e u) (hit : Q e u) (p : sc_pair Q H H) (xy : H x y) (q : Q x y) :
    ∀ a b c, G a b → H a c → SameRow Q b c := by
  obtain ⟨_,zero,turns,b⟩ := oc_source h
  obtain ⟨z,xz⟩ := g.1.1 x
  have xhit := (oc_share h g eu hit xz).mp ⟨H,y,p,xy,q⟩
  have row := ge_touch (ge_same_direction g p xz xy) (b.1 _ _ xhit) (b.1 _ _ q)
  have live := ex_live_e b.1 b.2.1
  exact fun _ _ _ ab ac => co_faithful b.1 zero live b.2.2.1.2
    (cf_outside b live) turns.1 g p (fun z => z y q) xz xy row ab ac

/-- The same symmetry tests all possible marks of a datum. Separation
is asked only along the proposed axis. At each accepted mark the two
tables are determined comparison by comparison. -/
theorem oc_select (h : oc_datum Q) :
    ∃ G, sc_pair Q G G ∧ (∃ x y, G x y ∧ Q x y) ∧
      (∀ x y z, G x y → G y z → SameRow Q x z) ∧
      (∀ H x y, sc_pair Q H H → H x y → Q x y →
        ∀ a b c, G a b → H a c → SameRow Q b c) ∧
      ∀ x y, G x y →
        ((∃ o M, oc_frame Q x o M) ↔ DistinctAxis Q x ∧ Q x y) ∧
        ∀ K L, rf_solution Q x K L ↔
          (DistinctAxis Q x ∧ Q x y) ∧
          Agree K (Dual Q x true) ∧ Agree L (Dual Q x false) := by
  obtain ⟨test,e,o,M,p⟩ := id h
  obtain ⟨G,u,_,_,g,eu,hit,_⟩ := p.2.2.2
  have old := oc_exact.mp h
  refine ⟨G,g,⟨e,u,eu,hit⟩,pc_involution (oc_source p).2.2.2 g eu hit,
    fun _ _ _ m xy q => oc_rigid p g eu hit m xy q,?_⟩
  intro x y xy
  have mark : (∃ o M, oc_frame Q x o M) ↔ DistinctAxis Q x ∧ Q x y :=
    (exists_congr fun _ => exists_congr fun _ => oc_marked).trans
      ((pc_frame old x).trans (and_congr Iff.rfl (oc_share p g eu hit xy)))
  refine ⟨mark,?_⟩
  intro K L
  apply oc_equation.trans
  exact and_congr ⟨fun a => mark.mp a.2,fun a => ⟨test,mark.mpr a⟩⟩ Iff.rfl

/-- Repeated names are exactly the obstruction to using the test
on its own for every mark. -/
theorem oc_names (h : oc_datum Q) (p : oc_frame Q e o M) (g : sc_pair Q G G)
    (eu : G e u) (hit : Q e u) :
    (∀ x y, G x y → Q x y → ∃ K L, rf_solution Q x K L) ↔
    (∀ x y, SameRow Q x y → x=y) := by
  apply Iff.trans _ (pc_all (oc_exact.mp h))
  constructor
  · intro all x test
    obtain ⟨y,xy⟩ := g.1.1 x
    exact all x y xy ((oc_share p g eu hit xy).mp test)
  exact fun all x y xy q => all x ⟨G,y,g,xy,q⟩

#print axioms oc_share
#print axioms oc_rigid
#print axioms oc_select
#print axioms oc_names
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
