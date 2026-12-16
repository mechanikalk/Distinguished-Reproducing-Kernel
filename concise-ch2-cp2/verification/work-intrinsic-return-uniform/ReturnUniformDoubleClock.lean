import ReturnUniformDoubleIndex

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


variable {U V : X → X → Prop}

open NativeIncidencePlane (Numeral)
variable {n m' : Nat}

variable {Y : Type} {R : Y → Y → Prop} {G : X → Y → Prop} {O A : Y}

/-- Transport each step, choosing representatives only for the two
    intermediate points of that step. -/
theorem uf_double_push (g : Bridge Q R G) (sep : ∀ s t, SameRow R s t → s=t)
    (go' : G o O) (gy : G y A) (r : gr_path (Chain (Reverse V) (Chain M U)) o n y) :
    gr_path (Chain (Reverse (ir_push G V)) (Chain (ir_push G M) (ir_push G U))) O n A := by
  let S := Chain (Reverse (ir_push G V)) (Chain (ir_push G M) (ir_push G U))
  refine r (fun i z => ∀ w, G z w → gr_path S O i w) ?_ ?_ A gy
  · intro w ow
    exact sep _ _ (g.same_row go' ow) ▸ gr_start S O
  rintro i z w ih ⟨t,tz,u,tu,uw⟩ b wb
  obtain ⟨c,zc⟩ := g.left z
  obtain ⟨l,tl⟩ := g.left t
  obtain ⟨k,uk⟩ := g.left u
  exact gr_extend (ih _ zc) ⟨l,⟨t,z,tl,zc,tz⟩,k,⟨t,u,tl,uk,tu⟩,⟨u,w,uk,wb,uw⟩⟩

/-- From the origin the rescaled motion separates elapsed indices,
    even though it has a stationary point on that very same axis. -/
theorem uf_double_clock (h : ex_joint Q e o M) (d : sc_pair Q U V)
    (ea : U e a) (ba : V b a) (ee : Projective.plus Q e e e b)
    (r : gr_path (Chain (Reverse V) (Chain M U)) o n y)
    (s : gr_path (Chain (Reverse V) (Chain M U)) o m' z) :
    SameRow Q y z ↔ n=m' := by
  obtain ⟨pin,Y,R,G,E,F,O,g,sep,de,do',st,_⟩ := ir_iff.mp (ex_reconstruct h)
  have pin' : DistinctAxis R E := fun _ row => sep _ _ row
  have p := (sx_table st).spine
  have k := ex_transport h g de do' pin'
  have t := ir_pair g d
  obtain ⟨A,da⟩ := g.left a
  obtain ⟨B,db⟩ := g.left b
  obtain ⟨j,dy⟩ := g.left y
  obtain ⟨l,dz⟩ := g.left z
  have eA : ir_push G U E A := ⟨e,a,de,da,ea⟩
  have bA : ir_push G V B A := ⟨b,a,db,da,ba⟩
  have step := (p.incidence.projective_plus p.moves _ _ _).mp
    ((ir_carry_plus pin pin' g de de de db).mp ee)
  obtain ⟨u,nu,uj⟩ := uf_double_count p sep k t eA bA step (uf_double_push g sep do' dy r)
  obtain ⟨v,nv,vl⟩ := uf_double_count p sep k t eA bA step (uf_double_push g sep do' dz s)
  have row := (ir_push_row g dy dz).trans (ge_rows t uj vl).symm
  have anc := (sx_table st).anchor
  constructor
  · intro yz
    have eq := sep _ _ (row.mp yz)
    exact Nat.le_antisymm
      (Nat.le_of_not_gt fun lt => ((index_order p anc nv nu).mpr (uf_double_less lt)).2 eq.symm)
      (Nat.le_of_not_gt fun lt => ((index_order p anc nu nv).mpr (uf_double_less lt)).2 eq)
  intro eq
  subst m'
  obtain ⟨_,_,_,only⟩ := index_value p (uf_double_index n)
  have uv := (only u nu).trans (only v nv).symm
  subst v
  exact row.mpr (fun _ => Iff.rfl)

#print axioms uf_double_push
#print axioms uf_double_clock
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
