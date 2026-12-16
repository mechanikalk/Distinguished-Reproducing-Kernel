import ReturnGeoDirectedMove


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


variable {J : X → X → Prop} {S : X → Prop}

variable {M N : X → X → Prop}

variable (p : ge_direct_map Q J)
include p

theorem ge_direct_walk (run : rb_walk Q e b M S a z) :
    ∃ T, rb_walk (ge_direct_twist Q J) e b M T a z ∧ ∀ t, T t ↔ S t := by
  apply run (fun A x y => ∃ T, rb_walk (ge_direct_twist Q J) e b M T x y ∧ ∀ t, T t ↔ A t)
  · exact fun _ _ ex by' => ⟨_,fun _ first _ => first _ _ ex by',fun _ => ge_direct_quiet p⟩
  rintro A x y u v ⟨T,w,eq⟩ xu yv
  exact ⟨_,fun R first step => step _ _ _ _ _ (w R first step) xu yv,fun _ =>
    exists_congr fun t => and_congr (not_congr (ge_direct_org p))
      (and_congr (eq t) (ge_direct_quiet p))⟩

theorem ge_direct_local (sep : ∀ {a b}, SameRow Q a b → a=b) (loc : rb_local Q e o) :
    rb_local (ge_direct_twist Q J) e o := by
  intro x y rx ry
  rcases loc x y ((ge_direct_ray p).mp rx) ((ge_direct_ray p).mp ry) with
    eq|eq|⟨A,_,B,_,_,z,m,n,ey,xz,w,h,r⟩
  · exact .inl eq
  · exact .inr (.inl eq)
  obtain ⟨_,l⟩ := ge_direct_pair p sep m
  obtain ⟨_,k⟩ := ge_direct_pair p sep n
  obtain ⟨_,t,q⟩ := ge_direct_walk p w
  exact .inr (.inr ⟨A,_,B,_,_,z,l,k,ey,xz,t,(q x).mpr h,
    fun a ha => (ge_direct_ray p).mpr (r a ((q a).mp ha))⟩)

theorem ge_direct_shift (unit : J e e)
    (off : ∀ {a b}, J a b → sx_quiet Q e a → sx_quiet Q e b)
    (h : rb_shift Q e o) : rb_shift (ge_direct_twist Q J) e o := by
  obtain ⟨M,a,m,ao,ae,oe,edge⟩ := h
  refine ⟨M,a,⟨m.total,m.onto,?_⟩,ao,⟨_,unit,ae⟩,oe,?_⟩
  · intro k _ _ _ _ nk xu yv
    exact (ge_direct_same p).trans ((m.compare (fun z => nk ((ge_direct_org p).mpr z))
      xu yv).trans (ge_direct_same p).symm)
  rintro t q ⟨x,u,tu,xu⟩
  obtain ⟨b,c,bc,bt,ct⟩ := edge u (off tu ((ge_direct_quiet p).mp q)) ⟨x,xu⟩
  exact ⟨b,c,bc,⟨_,tu,bt⟩,_,tu,ct⟩

theorem ge_direct_transport (sep : ∀ {a b}, SameRow Q a b → a=b)
    (unit : J e e) (off : ∀ {a b}, J a b → sx_quiet Q e a → sx_quiet Q e b)
    (comm : ∀ D, rb_turn Q D → ∀ {x y u v}, D x y → J x u → J y v → D u v)
    (h : rb_constraints Q e o) : ge_direct_test (ge_direct_twist Q J) e o := by
  refine ⟨ge_direct_shift p unit off h.2.1,ge_direct_local p sep h.2.2.1,?_⟩
  intro x
  obtain ⟨y,D,d,xy,al,u,a,ue,ra,same⟩ := h.2.2.2 x
  exact ⟨y,D,ge_direct_turn p sep d (comm D d),xy,(ge_direct_ali p).mpr al,u,a,ue,
    (ge_direct_ray p).mpr ra,(ge_direct_same p).mpr same⟩

theorem ge_direct_match (h : rb_constraints Q e o) (neq : e≠o) :
    ∃ A B : Nat → X → Prop, (∀ n, ∃ x t, A n x ∧ B n t) ∧
      (∀ n x y, A n x → A n y → x=y) ∧
      ∀ n m x t, A n x → B m t → (ge_direct_twist Q J x t ↔ n=m) := by
  obtain ⟨A,B,both,uni,test⟩ := (rr_matching h).mp ((rr_distinct h).mpr neq)
  refine ⟨A,fun m t => ∃ z, J t z ∧ B m z,?_,uni,?_⟩
  · intro n
    obtain ⟨x,t,hx,ht⟩ := both n
    obtain ⟨z,tz⟩ := p.1 t
    exact ⟨x,z,hx,t,p.2.1 tz,ht⟩
  rintro n m x t hx ⟨z,tz,hz⟩
  exact (ge_direct_read p tz).trans (test _ _ _ _ hx hz)

omit p

#print axioms ge_direct_walk
#print axioms ge_direct_local
#print axioms ge_direct_shift
#print axioms ge_direct_transport
#print axioms ge_direct_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
