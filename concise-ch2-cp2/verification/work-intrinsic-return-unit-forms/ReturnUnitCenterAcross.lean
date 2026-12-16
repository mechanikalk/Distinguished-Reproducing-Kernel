import ReturnUnitCenterBase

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
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}

variable {G : X → Y → Prop}

/-- A bridge carries every central contact map, including all choices
    of representatives in the target. -/
theorem mg_center_push (d : Bridge Q R G) (h : mg_center Q M) :
    mg_center R (Across G M) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨x,g⟩ := d.right i
    obtain ⟨u,m⟩ := h.1 x
    obtain ⟨j,k⟩ := d.left u
    exact ⟨j,x,u,g,m,k⟩
  · rintro _ _ _ _ ⟨_,_,i,a,j⟩ ⟨_,_,k,b,l⟩ edge
    exact (d.edge j l).mp (h.2.1 a b ((d.edge i k).mpr edge))
  rintro D t _ _ _ a _ ⟨x,u,g,m,k⟩ i j ⟨v,b,l,n,f⟩
  obtain ⟨z,w⟩ := d.right a
  exact project_rows d w f (h.2.2 _ (across_bridge d.flip t) m
    ⟨_,_,g,i,l⟩ ⟨_,_,k,j,w⟩ n)

/-- Transport the dichotomy via the original row relation and the intrinsic sum. -/
theorem mg_either_push (d : Bridge Q R G) (dz : G o O) (h : mg_either Q o M) :
    mg_either R O (Across G M) := by
  constructor
  · intro i
    obtain ⟨x,g⟩ := d.right i
    obtain ⟨u,m⟩ := h.1 x
    obtain ⟨j,k⟩ := d.left u
    exact ⟨j,x,u,g,m,k⟩
  rcases h.2 with fixed | neg
  · left
    rintro _ _ ⟨_,_,a,m,b⟩
    exact project_rows d a b (fixed m)
  right
  rintro _ _ ⟨_,_,a,m,b⟩
  exact (ir_carry_sum d a b dz).mp (neg m)

/-- Pull the law back across a bridge. The round trip may add aliases.
    Each original arrow remains among the transported arrows. -/
theorem mg_center_across (d : Bridge Q R G) (dz : G o O) (law : mg_center_law R O) :
    mg_center_law Q o := by
  intro M
  have lift {x y : X} (m : M x y) : Across (Reverse G) (Across G M) x y := by
    obtain ⟨a,i⟩ := d.left x
    obtain ⟨b,j⟩ := d.left y
    exact ⟨a,b,i,⟨x,y,i,m,j⟩,j⟩
  constructor
  · intro h
    have e := mg_either_push d.flip dz ((law _).mp (mg_center_push d h))
    exact ⟨h.1,e.2.imp (fun g _ _ k => g (lift k)) (fun g _ _ k => g (lift k))⟩
  intro h
  have c := mg_center_push d.flip ((law _).mpr (mg_either_push d dz h))
  exact ⟨h.1,fun a b => c.2.1 (lift a) (lift b),
    fun D t _ _ _ _ _ a k l b => c.2.2 D t (lift a) k l (lift b)⟩

#print axioms mg_center_push
#print axioms mg_either_push
#print axioms mg_center_across

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
