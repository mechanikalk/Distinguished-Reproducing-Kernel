import ReturnHomogeneousSlots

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

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


theorem hg_value (p : Spine Q e f o) (s : Bool) (ha : hg_vector Q e A)
    (hb : hg_vector Q e B) : ∃ u, Radial Q e u ∧ hg_form Q e f s A B u := by
  obtain ⟨_,ra,x⟩ := hg_slot_value p ha.1 hb.1
  obtain ⟨_,rb,y⟩ := hg_slot_value p ha.2.1 hb.2.1
  obtain ⟨_,rc,z⟩ := hg_slot_value p ha.2.2 hb.2.2
  obtain ⟨_,yz⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rb rc
  obtain ⟨_,ru,h⟩ := hg_sign_value p s ra yz.1
  exact ⟨_,ru,_,_,_,_,x,y,z,yz,h⟩

theorem hg_unique (p : Spine Q e f o) (l : hg_form Q e f s A B u)
    (r : hg_form Q e f s A B v) : u=v := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  obtain ⟨_,_,_,_,x',y',z',yz',h'⟩ := r
  obtain rfl := hg_slot_unique p x x'
  obtain rfl := hg_slot_unique p y y'
  obtain rfl := hg_slot_unique p z z'
  obtain rfl := (Seed.moves p.incidence p.moves).single p.origin yz yz'
  exact hg_sign_unique p h h'

theorem hg_adj (p : Spine Q e f o) (l : hg_form Q e f s A B u)
    (r : hg_form Q e f s B A v) : Adjoint Q e f u v := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  obtain ⟨_,_,_,_,x',y',z',yz',h'⟩ := r
  exact hg_sign_adj p (hg_slot_adj p x x')
    ((hg_slot_adj p y y').add p (hg_slot_adj p z z') yz yz') h h'

theorem hg_slot_axis (h : hg_slot Q e f a b u) : Radial Q e u := by
  obtain ⟨_,_,m⟩ := h
  exact product_axis m

theorem hg_mul_left (p : Spine Q e f o) (l : hg_form Q e f s A B u)
    (ka : hg_scale Q e f k A C) (ku : Times Q e f k u v) : hg_form Q e f s C B v := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  have rk := (product_axes ku).1
  obtain ⟨_,kx⟩ := p.product rk (hg_slot_axis x)
  obtain ⟨_,ky⟩ := p.product rk (hg_slot_axis y)
  obtain ⟨_,kz⟩ := p.product rk (hg_slot_axis z)
  obtain ⟨_,kw⟩ := p.product rk yz.1
  exact ⟨_,_,_,_,hg_slot_mul p x ka.1 kx,hg_slot_mul p y ka.2.1 ky,hg_slot_mul p z ka.2.2 kz,
    p.left_dist yz ky kz kw,hg_sign_mul p h kx kw ku⟩

theorem hg_add_left (p : Spine Q e f o) (l : hg_form Q e f s A B u)
    (r : hg_form Q e f s C B v) (ac : hg_plus Q e f A C U) (uv : Plus Q e f u v w) :
    hg_form Q e f s U B w := by
  obtain ⟨_,_,_,_,x,y,z,yz,h⟩ := l
  obtain ⟨_,_,_,_,x',y',z',yz',h'⟩ := r
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,ax⟩ := ops.sum_exists p.origin (hg_slot_axis x) (hg_slot_axis x')
  obtain ⟨_,ay⟩ := ops.sum_exists p.origin (hg_slot_axis y) (hg_slot_axis y')
  obtain ⟨_,az⟩ := ops.sum_exists p.origin (hg_slot_axis z) (hg_slot_axis z')
  obtain ⟨_,aw⟩ := ops.sum_exists p.origin yz.1 yz'.1
  exact ⟨_,_,_,_,hg_slot_add p x x' ac.1 ax,hg_slot_add p y y' ac.2.1 ay,
    hg_slot_add p z z' ac.2.2 az,p.plus_medial ay az yz yz' aw,hg_sign_add p h h' ax aw uv⟩

theorem hg_lift (p : Spine Q e f o) (g : Grid Q e f a b x) (h : Grid Q e f c d y)
    (s : Bool) (u : X) :
    hg_form Q e f s (e,a,b) (e,c,d) u ↔ Projective.form Q e s x y u := by
  have first : hg_slot Q e f e e e := ⟨e,adjoint_unit p,p.unit_left (.inl rfl)⟩
  have read : ∀ v, hg_form Q e f s (e,a,b) (e,c,d) v → Projective.form Q e s x y v := by
    rintro v ⟨w,_,_,_,t,⟨_,ca,ma⟩,⟨_,cb,mb⟩,add,ans⟩
    have wt : w=e := hg_slot_unique p t first
    subst w
    refine ⟨_,pair_grid p g h ca cb ma mb add,?_⟩
    cases s
    · exact (p.incidence.projective_plus p.moves _ _ _).mpr ans
    exact (p.incidence.projective_plus p.moves _ _ _).mpr ans
  refine ⟨read u,fun m => ?_⟩
  have va : hg_vector Q e (e,a,b) := ⟨.inl rfl,g.1,g.2.1⟩
  have vb : hg_vector Q e (e,c,d) := ⟨.inl rfl,h.1,h.2.1⟩
  obtain ⟨_,_,val⟩ := hg_value p s va vb
  exact HistoricalGram.entry_unique p (read _ val) m ▸ val

#print axioms hg_value
#print axioms hg_unique
#print axioms hg_adj
#print axioms hg_slot_axis
#print axioms hg_mul_left
#print axioms hg_add_left
#print axioms hg_lift

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
