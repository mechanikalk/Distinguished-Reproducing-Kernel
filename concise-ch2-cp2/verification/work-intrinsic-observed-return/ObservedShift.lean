import ObservedClock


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

local notation "L" => Links K

/-- As long as the second column has not moved, adding it to
    the first does not change the first horizontal reading. -/
theorem ob_along (q : ob_frame K e f o) (sy : Same L e o y)
    (c : JointColumn K o x y z) : Same L e x z := by
  obtain ⟨w,off,k,D,_,d,ox,wz⟩ := c
  apply d.keep q.2.2.2.1 _ ox wz
  rcases off with h|⟨M,N,m,yw⟩
  · subst w
    exact ident
  exact (m.parallel.compare q.2.2.2.1 (m.fixes q.2.2.1 (ob_zero q)) yw).mp sy

/-- Any path changing the second column must actually use a
    displacement based at that column. Before then the columns
    cannot reach the diagonal, because their first readings differ. -/
theorem ob_shift (q : ob_frame K e f o) (gx : Grid L e f e o x)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v)
    (path : JointPath K o x y u v) (different : h≠e) :
    ∃ k D, ¬ Origin L k ∧ AlongPencil L k D ∧ D o y := by
  let target := ∃ k D, ¬ Origin L k ∧ AlongPencil L k D ∧ D o y
  let S := fun a b => (b=y ∧ ¬ Same L e o a) ∨ target
  have st : JointStable K o S := by
    constructor
    · rintro a b c step (⟨rfl,ne⟩|yes)
      · exact .inl ⟨rfl,fun h => ne (link h (flip (ob_along q gy.2.2.1 step)))⟩
      exact .inr yes
    constructor
    · rintro a b c ⟨_,_,k,D,nk,d,ob,_⟩ (⟨rfl,_⟩|yes)
      · exact .inr ⟨k,D,nk,d,ob⟩
      exact .inr yes
    rintro a b (⟨rfl,n⟩|yes)
    · exact (n gy.2.2.1).elim
    exact .inr yes
  have ne : ¬ Same L e o x := by
    intro hx
    have low := link hx (flip gx.2.2.1)
    apply q.2.2.2.1
    intro z h
    obtain ⟨_,_,r⟩ := q.2.2.2.2 _ _ h
    exact r.active ((r.spine.silent (.inl rfl) low).symm ▸ r.spine.origin)
  exact (path S st (.inl ⟨rfl,ne⟩)).resolve_left (fun old => ob_change q gy gv different old.1)

/-- The linked rescaling taking the horizontal unit to the clock
    height takes the vertical unit to that same height, up to a row. -/
theorem ob_rescale (q : ob_frame K e f o)
    (gy : Grid L e f o h y) (gv : Grid L e f o e v)
    (m : LinkedPair K M N) (eh : M e h) (vu : M v u) : SameRow L u y := by
  apply ob_rows q
  intro i fi r
  obtain ⟨_,gf,_,nf⟩ := ob_height r fi
  have p := r.spine
  obtain ⟨_,prod⟩ := p.product gy.2.1 gf.2.1
  have hy := (px_grid p gf nf prod _ _).mp gy
  have hv := (px_grid p gf nf (p.unit_left gf.2.1) _ _).mp gv
  have scale := (script_sign_linked_read r m eh).2.2 v u vu
  obtain ⟨_,_,_,_,_,av,ma,mb,au⟩ := (p.incidence.projective_scale p.moves _ _ _).mp scale
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves hv av (fun _ => Iff.rfl)
  obtain rfl := p.incidence.rays.single ma (p.times_zero_right gy.2.1)
  obtain rfl := p.incidence.rays.single mb prod
  exact p.labels au hy

#print axioms ob_along
#print axioms ob_shift
#print axioms ob_rescale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
