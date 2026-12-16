import ReturnRowBase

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
variable {p q r s l' m' a' b' x' y' u' v' f' : Y}

theorem rw_pair (d : Bridge Q R F) (m : pmv_pair Q H J) :
    pmv_pair R (ir_push F H) (ir_push F J) := by
  refine ⟨ir_line d m.1,ir_line d m.2.1,?_⟩
  rintro a b c w ⟨x,u,dx,du,xu⟩ ⟨y,v,dy,dv,yv⟩
  exact fun hit => (d.edge du dv).mp (m.2.2 xu yv ((d.edge dx dy).mpr hit))

theorem rw_bridge (d : Bridge Q R F) (b : Bridge Q Q D) :
    Bridge R R (ir_push F D) := by
  refine ⟨ir_total d b.left,ir_onto d b.right,?_⟩
  rintro a c u v ⟨x,y,dx,dy,xy⟩ ⟨w,z,dw,dz,wz⟩
  exact (d.edge dx dw).symm.trans ((b.edge xy wz).trans (d.edge dy dz))

theorem rw_shift (d : Bridge Q R F) (m : pmx_map Q M) : pmx_map R (ir_push F M) := by
  refine ⟨ir_total d m.1,ir_onto d m.2.1,?_⟩
  rintro k a b u v nk ⟨x,i,dx,di,xi⟩ ⟨y,j,dy,dj,yj⟩ h
  obtain ⟨t,dt⟩ := d.right k
  exact (ir_same d dt di dj).mp (m.2.2 (fun z => nk ((d.origin dt).mp z))
    xi yj ((ir_same d dt dx dy).mpr h))

theorem rw_displace (d : Bridge Q R F) (de : F e E) (df : F f f') (s : rw_step Q e f M) :
    rw_step R E f' (ir_push F M) := by
  rintro x' u' ⟨x,u,dx,du,xu⟩
  rcases s x u xu with ⟨t,r,ut⟩|⟨xe,rx|⟨t,a,V,r,ut,v,xa,ra⟩⟩
  · obtain ⟨t',dt,_,rt⟩ := d.ray de r
    exact .inl ⟨_,rt,(d.edge du dt).mp ut⟩
  · exact .inr ⟨(d.edge dx de).mp xe,.inl ((ir_aligned d de dx).mp rx)⟩
  obtain ⟨t',dt,_,rt⟩ := d.ray df r
  obtain ⟨a',da⟩ := d.left a
  exact .inr ⟨(d.edge dx de).mp xe,.inr
    ⟨_,_,_,rt,(d.edge du dt).mp ut,rw_bridge d v,⟨_,_,dx,da,xa⟩,(ir_aligned d de da).mp ra⟩⟩

theorem rw_twice (d : Bridge Q R F) (dx : F x x') (dy : F y y') (xy : Chain H H x y) :
    Chain (ir_push F H) (ir_push F H) x' y' := by
  obtain ⟨w,xw,wy⟩ := xy
  obtain ⟨w',dw⟩ := d.left w
  exact ⟨w',⟨x,w,dx,dw,xw⟩,⟨w,y,dw,dy,wy⟩⟩

theorem rw_cycle (d : Bridge Q R F) (de : F e E) (da : F a a')
    (path : op_path P (Chain H H) (Chain J J) e a) :
    op_path (ir_push F P) (Chain (ir_push F H) (ir_push F H))
      (Chain (ir_push F J) (ir_push F J)) E a' := by
  obtain ⟨b,c,k,z,be,bc,cz,ka,kz⟩ := path
  obtain ⟨_,db⟩ := d.left b
  obtain ⟨_,dc⟩ := d.left c
  obtain ⟨_,dk⟩ := d.left k
  obtain ⟨_,dz⟩ := d.left z
  exact ⟨_,_,_,_,rw_twice d db de be,⟨b,c,db,dc,bc⟩,rw_twice d dc dz cz,
    rw_twice d dk da ka,⟨k,z,dk,dz,kz⟩⟩

theorem rw_compare (d : Bridge Q R F) (de : F e E) (do' : F o O)
    (g : rw_grid Q e o D P) : rw_grid R E O (ir_push F D) (ir_push F P) := by
  obtain ⟨⟨T,i,j,t,ei,je,ne⟩,grid⟩ := g
  obtain ⟨_,di⟩ := d.left i
  obtain ⟨_,dj⟩ := d.left j
  refine ⟨⟨_,_,_,rw_pair d t,⟨e,i,de,di,ei⟩,⟨j,e,dj,de,je⟩,
    fun row => ne ((ir_push_row d di dj).mpr row)⟩,?_⟩
  intro a' ra
  obtain ⟨a,da⟩ := d.right a'
  rcases grid a ((ir_aligned d de da).mpr ra) with row|⟨H,J,k,u,v,p,ek,ka,eu,kv,uv,cy,path⟩
  · exact .inl ((ir_push_row d da do').mp row)
  obtain ⟨_,dk⟩ := d.left k
  obtain ⟨_,du⟩ := d.left u
  obtain ⟨_,dv⟩ := d.left v
  exact .inr ⟨_,_,_,_,_,rw_pair d p,⟨_,_,de,dk,ek⟩,⟨_,_,dk,da,ka⟩,⟨_,_,de,du,eu⟩,
    ⟨_,_,dk,dv,kv⟩,⟨_,_,du,dv,uv⟩,fun ae => rw_twice d da de (cy ((d.edge da de).mpr ae)),
    rw_cycle d de da path⟩

/-- Arbitrary correspondence, including many names on either side.
    All six marked witnesses, including the shared phase, move together. -/
theorem rw_across (d : Bridge Q R F) (de : F e E) (do' : F o O) (df : F f f')
    (w : rw_marked Q e o f M D P) :
    rw_marked R E O f' (ir_push F M) (ir_push F D) (ir_push F P) := by
  obtain ⟨sym,m,oe,q,b,fe,s,g⟩ := w
  exact ⟨ir_push_sym d sym,rw_shift d m,⟨_,_,do',de,oe⟩,ir_quiet d de df q,
    rw_bridge d b,⟨_,_,df,de,fe⟩,rw_displace d de df s,rw_compare d de do' g⟩

theorem rw_transfer (d : Bridge Q R F) (de : F e E) (w : rw_at Q e) : rw_at R E := by
  obtain ⟨o,f,M,D,P,h⟩ := w
  obtain ⟨_,dz⟩ := d.left o
  obtain ⟨_,df⟩ := d.left f
  exact ⟨_,_,_,_,_,rw_across d de dz df h⟩

theorem rw_invariant (d : Bridge Q R F) (de : F e E) : rw_at Q e ↔ rw_at R E :=
  ⟨rw_transfer d de,rw_transfer d.flip de⟩

#print axioms rw_pair
#print axioms rw_bridge
#print axioms rw_shift
#print axioms rw_displace
#print axioms rw_twice
#print axioms rw_cycle
#print axioms rw_compare
#print axioms rw_across
#print axioms rw_transfer
#print axioms rw_invariant
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
