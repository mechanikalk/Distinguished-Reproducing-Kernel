import ReturnInteriorColumn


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

/-- Membership in an open ball can be read in the compact table. -/
def it_below (K : X → X → X → Prop) (b u : X) :=
  Range.Precedes K u b ∧ ¬ Range.Precedes K b u

/-- At the level of attainable outputs, compare independently
    obtained labels with opposite readings of just one pair. -/
def it_patch (K : X → X → X → Prop) (U : X → Prop) :=
  ∀ c, (∃ x y z w u v, K x y u ∧ K z w v ∧ U u ∧ U v ∧ K u v c) ↔
    ∃ a h s t, K a h s ∧ K h a t ∧ U s ∧ U t ∧ K s t c

theorem it_open (r : ReturnsAt K e f o) (full : cl_full K) (b : X) :
    it_patch K (it_below K b) := by
  intro c
  constructor
  · rintro ⟨x,y,z,w,u,v,xy,zw,⟨ub,lt⟩,⟨vb,_⟩,uv⟩
    obtain ⟨a,s,t,ae,ea,_,copy,_,cap⟩ := it_uniform r full xy zw
    obtain ⟨sb,tb,strict⟩ := cap b ub vb
    exact ⟨a,e,s,t,ae,ea,⟨sb,(strict lt).1⟩,⟨tb,(strict lt).2⟩,(copy c).1.mp uv⟩
  rintro ⟨a,h,s,t,ah,ha,hs,ht,st⟩
  exact ⟨a,h,h,a,s,t,ah,ha,hs,ht,st⟩

theorem it_small (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b) :
    ∃ v y, K y e v ∧ K e y v ∧ ¬ Origin (Links K) v ∧
      Range.Precedes K v e ∧ it_below K b v := by
  obtain ⟨p,anc,_,ag⟩ := geometry r
  obtain ⟨_,_,bb,_⟩ := pair_value p b b
  obtain ⟨y,v,_,ye,fv,nv,inside,vv,lt⟩ :=
    it_tiny r (diagonal_square p anc bb) ((diagonal_live p bb).mp nb)
  have le := (norm_test p anc _ _).mp lt.1
  exact ⟨v,y,ye,(ag _ _ _).mpr (reverse_compact p ((ag _ _ _).mp ye) fv),nv,
    ((fi_raw r v).mp inside).1,(Range.radius_iff r vv bb).mpr le,
    fun ge => lt.2 (norm_antisymm p le ((Range.radius_iff r bb vv).mp ge))⟩

/-- The two sets of allowed labels can differ. All that is needed
    on the input side is a neighborhood of zero, on the output side
    the first label must avoid the exterior. -/
theorem it_near (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (test : ∀ x y u v c, K x e u → K e x u → K y e v → K e y v →
      it_below K b u → it_below K b v → K u v c →
      ∃ a h s t, K a h s ∧ K h a t ∧ K s t c ∧ ¬ UnitExterior (Links K) s) :
    cl_full K := by
  obtain ⟨v,y,ye,ey,nv,ve,small⟩ := it_small r nb
  apply it_force r ye ey nv ve nb
  intro x u xe ex ub bu _ _
  obtain ⟨c,uv⟩ := Escape.table_value r u v
  obtain ⟨a,h,s,t,ah,ha,st,safe⟩ := test x y u v c xe ex ye ey ⟨ub,bu⟩ small uv
  exact ⟨a,h,s,t,c,ah,ha,st,uv,fun bad => safe ((fi_out r s).mpr bad)⟩

theorem it_region (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    {U : X → Prop} (small : ∀ u, it_below K b u → U u)
    (safe : ∀ u, U u → ¬ UnitExterior (Links K) u)
    (test : it_patch K U) : cl_full K := by
  apply it_near r nb
  intro x y u v c xe _ ye _ ub vb uv
  obtain ⟨a,h,s,t,ah,ha,us,_,st⟩ :=
    (test c).mp ⟨x,e,y,e,u,v,xe,ye,small u ub,small v vb,uv⟩
  exact ⟨a,h,s,t,ah,ha,st,safe s us⟩

/-- The two attainable sets coincide on any single nontrivial open
    ball contained in the unit ball exactly when full growth holds. -/
theorem it_patch_iff (r : ReturnsAt K e f o) (nb : ¬ Origin (Links K) b)
    (be : Range.Precedes K b e) : it_patch K (it_below K b) ↔ cl_full K := by
  refine ⟨?_,fun full => it_open r full b⟩
  intro test
  exact it_region r nb (fun _ h => h)
    (fun u h out => ((fi_out r u).mp out).2 (Range.chain r h.1 be)) test

/-- A single equality on the actual hyperbolic interior. -/
theorem it_ball_iff (r : ReturnsAt K e f o) :
    it_patch K (UnitInterior (Links K)) ↔ cl_full K := by
  refine ⟨it_region r r.spine.unit (fun u h => (fi_raw r u).mpr h) (fun _ => it_safe r),?_⟩
  intro full c
  constructor
  · rintro ⟨x,y,z,w,u,v,xy,zw,iu,iv,uv⟩
    obtain ⟨a,h,s,t,ah,ha,sm,tm,st⟩ := (it_open r full e c).mp
      ⟨x,y,z,w,u,v,xy,zw,(fi_raw r u).mp iu,(fi_raw r v).mp iv,uv⟩
    exact ⟨a,h,s,t,ah,ha,(fi_raw r s).mpr sm,(fi_raw r t).mpr tm,st⟩
  rintro ⟨a,h,s,t,ah,ha,hs,ht,st⟩
  exact ⟨a,h,h,a,s,t,ah,ha,hs,ht,st⟩

#print axioms it_below
#print axioms it_patch
#print axioms it_open
#print axioms it_small
#print axioms it_near
#print axioms it_region
#print axioms it_patch_iff
#print axioms it_ball_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
