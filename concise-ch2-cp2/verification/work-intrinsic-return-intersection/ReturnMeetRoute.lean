import ReturnMeetIndependent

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

variable {g : X}

/-- Any target reading can be reached while preserving the other
direction. The number of steps is zero, one or two. -/
theorem mt_route (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b) (r : mt_st_rot Q M)
    (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y) (x t : X) :
    ∃ T z, Generation.Parallel Q T ∧ T x z ∧ Same Q a z t ∧ Same Q f x z := by
  obtain ⟨y,xy⟩ := r.1.total x
  obtain ⟨z,yz⟩ := r.1.total y
  rcases mt_visit sym d r move xy yz t with h|h|h
  · exact ⟨Eq,x,⟨fun v => ⟨v,rfl⟩,fun v => ⟨v,rfl⟩,by
      rintro _ _ _ _ _ _ rfl rfl
      exact Iff.rfl⟩,rfl,h,fun _ _ => Iff.rfl⟩
  · exact ⟨M,y,r.1,xy,h,keep _ _ xy⟩
  exact ⟨_,z,(mt_join sym r r).1,⟨y,xy,yz⟩,h,
    fun t rt => (keep _ _ xy _ rt).trans (keep _ _ yz t rt)⟩

theorem mt_restore (sym : ∀ x y, Q x y → Q y x)
    (m : Generation.Parallel Q M) (xy : M x y) (uv : M u v) (s : SameRow Q y v) :
    SameRow Q x u := by
  have back : Generation.Parallel Q (fun x y => M y x) :=
    ⟨m.onto,m.total,fun n l p => (m.compare n l p).symm⟩
  exact dc_parallel_row sym back xy uv s

/-- Transport a pair of identical readings back to the reference,
where the isolated return chooses a single label. -/
theorem mt_single (sym : ∀ x y, Q x y → Q y x) (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (isolate : ∀ x, Same Q a e x → Same Q f e x → x=e)
    (r : mt_st_rot Q M) (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : mt_st_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q a x y)
    (p : Same Q a x y) (q : Same Q f x y) : SameRow Q x y := by
  obtain ⟨_,u,m,xu,ue,_⟩ := mt_route sym ab r move keep x e
  obtain ⟨v,yv⟩ := m.total y
  obtain ⟨_,w,n,uw,we,uw'⟩ := mt_route sym fg s swing hold u e
  obtain ⟨z,vz⟩ := n.total v
  have lift {k : X} (nk : ¬ Origin Q k) (h : Same Q k x y) : Same Q k w z :=
    (n.compare nk uw vz).mp ((m.compare nk xu yv).mp h)
  have ew : Same Q a e w := fun t rt => (ue _ rt).symm.trans (uw' t rt)
  have eq := isolate w ew (fun t rt => (we _ rt).symm)
  have ez := isolate z (fun t rt => (ew t rt).trans (lift (fun h => h a ab.1) p t rt))
    (fun t rt => (we t rt).symm.trans (lift (fun h => h f fg.1) q t rt))
  apply mt_restore sym m xu yv
  apply mt_restore sym n uw vz
  subst z
  subst w
  exact fun _ => Iff.rfl

#print axioms mt_route
#print axioms mt_restore
#print axioms mt_single
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
