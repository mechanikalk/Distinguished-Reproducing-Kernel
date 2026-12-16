import ReturnPolarityBase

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


variable {P R U V A B T : X → X → Prop}

theorem po_move_quiet (d : Equivalent Q R) : sx_quiet Q x y ↔ sx_quiet R x y :=
  ⟨fun h t rt yt => h t ((d.radial _ _).mpr rt) ((d _ _).mpr yt),
    fun h t rt yt => h t ((d.radial _ _).mp rt) ((d _ _).mp yt)⟩

theorem po_move_bridge (d : Equivalent Q R) (b : Bridge Q Q D) : Bridge R R D :=
  ⟨b.left,b.right,fun xy uv => (d _ _).symm.trans ((b.edge xy uv).trans (d _ _))⟩

theorem po_move_pair (d : Equivalent Q R) (h : sc_pair Q U V) : sc_pair R U V := by
  have line {H : X → X → Prop} (v : LineMotion Q H) : LineMotion R H :=
    ⟨v.1,v.2.1,fun xy k => (aligned_change d k _).symm.trans
      ((v.2.2 xy k).trans (aligned_change d k _))⟩
  exact ⟨line h.1,line h.2.1,fun xu yv => (d _ _).symm.trans ((h.2.2 xu yv).trans (d _ _))⟩

theorem po_move_cross (d : Equivalent Q R) (h : ge_cross Q e U V) : ge_cross R e U V := by
  intro P T pair
  obtain ⟨x,y,v,w,t,ex,ey,yv,xw,wt,vt⟩ := h _ _ (po_move_pair d.reverse pair)
  exact ⟨x,y,v,w,t,(d _ _).mp ex,ey,yv,xw,wt,(d _ _).mp vt⟩

/-- A walk uses the same arrows and endpoints. At each stage it
    produces an equivalent layer, without equating predicates. -/
theorem po_move_walk (d : Equivalent Q R) {S : X → Prop} (w : ge_walk Q e M S a) :
    ∃ T, ge_walk R e M T a ∧ ∀ z, S z ↔ T z := by
  apply w (fun A x => ∃ B, ge_walk R e M B x ∧ ∀ z, A z ↔ B z)
  · intro x ex
    exact ⟨_,fun _ init _ => init x ex,fun _ => po_move_quiet d⟩
  rintro A x y ⟨B,u,eq⟩ xy
  refine ⟨sx_next R B,fun P init step => step _ _ _ (u P init step) xy,?_⟩
  intro z
  exact exists_congr fun t => and_congr (not_congr (d.origin t))
    (and_congr (eq t) (po_move_quiet d))

theorem po_move_axis (d : Equivalent Q R) (loc : ge_axis Q e o) : ge_axis R e o := by
  intro a ra
  rcases loc a ((d.radial e a).mpr ra) with eq|⟨U,V,S,p,c,w,sa,r⟩
  · exact .inl eq
  obtain ⟨T,u,eq⟩ := po_move_walk d w
  exact .inr ⟨U,V,T,po_move_pair d p,po_move_cross d c,u,(eq _).mp sa,
    fun x tx => (d.radial _ _).mp (r x ((eq x).mpr tx))⟩

/-- Changing only the incidence predicate preserves the original marks,
    the original displacement and all the paired motions. -/
theorem po_move (g : gr_base Q e o M) (d : Equivalent Q R) : gr_base R e o M := by
  obtain ⟨sym,⟨p,oe,step⟩,loc,turn,f,y,D,nf,ef,b,fy,ey,c⟩ := g
  refine ⟨fun x y h => (d y x).mp (sym x y ((d x y).mpr h)),
    ⟨parallel_under d p,oe,?_⟩,po_move_axis d loc,?_,f,y,D,
    fun z => nf ((d.origin f).mpr z),(po_move_quiet d).mp ef,po_move_bridge d b,fy,
    (aligned_change d _ _).mp ey,po_move_cross d c⟩
  · intro i j ij
    exact (step i j ij).imp (d _ _).mp fun ⟨a,ra,ja⟩ => ⟨a,(d.radial _ _).mp ra,(d _ _).mp ja⟩
  intro x
  obtain ⟨a,P,h,xa,ea⟩ := turn x
  exact ⟨a,P,po_move_bridge d h,xa,(aligned_change d _ _).mp ea⟩

theorem po_move_return (g : gr_return Q e o M) (d : Equivalent Q R) :
    gr_return R e o M := by
  refine ⟨po_move g.1 d,?_⟩
  intro x rx
  obtain ⟨y,xy,move⟩ := g.2 x ((d.radial _ _).mpr rx)
  exact ⟨y,xy,fun row => move (fun t => (d x t).trans ((row t).trans (d y t).symm))⟩

#print axioms po_move_quiet
#print axioms po_move_bridge
#print axioms po_move_pair
#print axioms po_move_cross
#print axioms po_move_walk
#print axioms po_move_axis
#print axioms po_move
#print axioms po_move_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
