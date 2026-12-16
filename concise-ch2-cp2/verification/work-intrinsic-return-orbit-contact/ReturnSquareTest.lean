import ReturnSquareCayley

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


/-- Two Cayley readings suffice. Doubling the second reading and
subtracting the first gives 3x. -/
theorem sq_skew (p : Spine Q e f o) (anc : Anchor Q e) (rt : Radial Q e t)
    (test : ∀ {c u}, UnitFactor Q e f c → Times Q e f c c u → CommutesAt Q e f t u)
    (ax : Adjoint Q e f x y) (xy : Plus Q e f x y o) : CommutesAt Q e f t x := by
  rcases p.split ax.radial with z|nx
  · obtain rfl := p.pin z
    exact ⟨_,p.times_zero_right rt,p.times_zero_left rt⟩
  have ops := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨d,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨l,three⟩ := ops.sum_exists p.origin two.1 re
  obtain ⟨b,dx⟩ := p.product two.1 ax.radial
  obtain ⟨j,lx⟩ := p.product three.1 ax.radial
  have xx := p.right_dist two (p.unit_left ax.radial) (p.unit_left ax.radial) dx
  have bx := p.right_dist three dx (p.unit_left ax.radial) lx
  obtain ⟨c,yy⟩ := ops.sum_exists p.origin ax.1 ax.1
  have bc := ax.add p ax xx yy
  have zero := p.plus_medial xx yy xy xy (ops.plus_zero (zero_axis p.origin) p.origin)
  have nb : ¬ Origin Q b := fun z => nx (p.double_zero ⟨b,z,xx⟩)
  obtain ⟨k,rk,kb,_⟩ := p.divide_right xx.1 nb re
  obtain ⟨i,kk⟩ := ops.sum_exists p.origin rk rk
  obtain ⟨_,kx⟩ := p.product rk ax.radial
  obtain ⟨_,ix⟩ := p.product kk.1 ax.radial
  have ix : Times Q e f i x e := ops.single p.origin (p.right_dist kk kx kx ix) (p.left_dist xx kx kx kb) ▸ ix
  obtain ⟨s,xi⟩ := ops.sum_exists p.origin ax.radial kk.1
  obtain ⟨r,bk⟩ := ops.sum_exists p.origin xx.1 rk
  have s1 := sq_decode p rt test ax xy nx ix xi
  have s2 := sq_decode p rt test bc zero nb kb bk
  obtain ⟨_,bb⟩ := ops.sum_exists p.origin xx.1 xx.1
  obtain ⟨_,wi⟩ := ops.sum_exists p.origin bb.1 kk.1
  have rr := p.plus_medial bk bk bb kk wi
  have jx := add_chain p xx (ops.commute p.origin bx) bb
  have js := add_chain p (ops.commute p.origin jx) xi wi
  have tj := commute_remainder p (ops.commute p.origin js) s1 (cayley_sum p rr s2 s2)
  have one : CommutesAt Q e f t e := ⟨_,p.unit_right rt,p.unit_left rt⟩
  exact commute_factor p (sq_three p anc two three) lx
    (cayley_sum p three (cayley_sum p two one one) one) tj

/-- Apply the two readings in each slot. -/
theorem sq_both (p : Spine Q e f o) (anc : Anchor Q e)
    (test : ∀ {c u d v}, UnitFactor Q e f c → Times Q e f c c u →
      UnitFactor Q e f d → Times Q e f d d v → CommutesAt Q e f u v)
    (ax : Adjoint Q e f x a) (xa : Plus Q e f x a o)
    (by' : Adjoint Q e f y b) (yb : Plus Q e f y b o) : CommutesAt Q e f x y := by
  refine sq_skew p anc ax.radial ?_ by' yb
  intro c u unit cc
  obtain ⟨_,ux,xu⟩ := sq_skew p anc (product_axis cc) (fun d dd => test unit cc d dd) ax xa
  exact ⟨_,xu,ux⟩

/-- Compare only doubled paths. The intermediate names are arbitrary. -/
theorem sq_transfer (b : Bridge Q R F)
    (test : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      rs_natural Q (Chain D D) (Chain H H)) :
    ∀ D H, sc_pair R D D → sc_pair R H H →
      rs_natural R (Chain D D) (Chain H H) := by
  have twice {D : Y → Y → Prop} {a c : X} {x z : Y} (ax : F a x) (cz : F c z)
      (run : Chain D D x z) : Chain (ir_push (Reverse F) D) (ir_push (Reverse F) D) a c := by
    obtain ⟨y,xy,yz⟩ := run
    obtain ⟨i,iy⟩ := b.right y
    exact ⟨i,⟨_,_,ax,iy,xy⟩,⟨_,_,iy,cz,yz⟩⟩
  intro D H d h x y u v t xu xy yt uv
  obtain ⟨a,ax⟩ := b.right x
  obtain ⟨l,ly⟩ := b.right y
  obtain ⟨c,cu⟩ := b.right u
  obtain ⟨i,iv⟩ := b.right v
  obtain ⟨j,jt⟩ := b.right t
  exact (ir_push_row b jt iv).mp (test _ _ (ir_pair b.flip d) (ir_pair b.flip h)
    (twice ax cu xu) (twice ax ly xy) (twice ly jt yt) (twice cu iv uv))

theorem sq_product (p : Spine Q e f o) (anc : Anchor Q e) (ax : ct_axis Q e o)
    (sep : ∀ x y, SameRow Q x y → x=y)
    (test : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      rs_natural Q (Chain D D) (Chain H H))
    {c u d v : X} (a : UnitFactor Q e f c) (cc : Times Q e f c c u)
    (b : UnitFactor Q e f d) (dd : Times Q e f d d v) :
    CommutesAt Q e f u v := by
  obtain ⟨D,L,ec⟩ := rs_common p anc ax a
  obtain ⟨H,T,ed⟩ := rs_common p anc ax b
  obtain ⟨_,cu⟩ := L.1.1 c
  obtain ⟨_,dv⟩ := T.1.1 d
  have eu : Chain D D e u := ⟨_,ec,p.incidence.rays.single (sc_product p L ec a.radial cu) cc ▸ cu⟩
  have ev : Chain H H e v := ⟨_,ed,p.incidence.rays.single (sc_product p T ed b.radial dv) dd ▸ dv⟩
  obtain ⟨_,vu⟩ := (sc_join L L).1.1 v
  obtain ⟨_,uv⟩ := (sc_join T T).1.1 u
  obtain rfl := sep _ _ (test D H L T eu ev vu uv)
  exact ⟨_,sc_product p (sc_join L L) eu (product_axis dd) vu,
    sc_product p (sc_join T T) ev (product_axis cc) uv⟩

/-- Restrict the simultaneous test to squares, with no hypothesis
that a simultaneous motion itself possesses a simultaneous root. -/
theorem sq_units (g : uc_base Q e o G)
    (test : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      co_overlap Q (Chain D D) (Chain H H)) : uc_process Q e o G := by
  have st := uc_stage g
  obtain ⟨_,_,_,_,_,trial⟩ := g.2.2.2.2
  have out := co_outside st.1 trial (mt_ne g.2.1 (g.2.2.1 e (.inl rfl)))
  have natural : ∀ D H, sc_pair Q D D → sc_pair Q H H →
      rs_natural Q (Chain D D) (Chain H H) := by
    intro D H d h x y u v t xu xy yt uv
    have s := sc_join d d
    exact co_natural st.1 st.2.1 (ex_live_e st.1 g.2.1) st.2.2.2.2 out
      g.2.2.2.1 ⟨s.1.1,s.1.2.1,fun a b => s.2.2 a b⟩ (sc_join h h)
      (test D H d h) xu xy yt uv
  obtain ⟨Y,R,F,E,I,O,b,sep,_,de,dz,p,anc⟩ := uc_plane g
  have ax := rs_orbit_map b de dz sep (uc_initial g)
  apply uc_edges.mpr
  refine ⟨g,(uc_skew_iff g b de dz sep p anc).mpr ?_⟩
  intro x a y k i z j w
  exact sq_both p anc (fun u uu v vv => sq_product p anc ax sep
    (sq_transfer b natural) u uu v vv) i z j w

/-- On either face a common positive comparison for the products
of squares suffices to infer the same for the motions themselves. -/
theorem sq_test (h : cf_frame Q e o M) :
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q (Chain D D) (Chain H H)) ↔
    (∀ D H, sc_pair Q D D → sc_pair Q H H → co_overlap Q D H) := by
  obtain ⟨sym,A,N,a,b⟩ := cf_marked.mp ⟨M,h⟩
  constructor
  · intro test
    apply (uc_before sym a b).mpr
    apply sq_units b
    intro D H d l
    exact (uc_common a).mp (test D H ((uc_same_actions sym a b).mpr d)
      ((uc_same_actions sym a b).mpr l))
  exact fun t D H d l => t _ _ (sc_join d d) (sc_join l l)

#print axioms sq_skew
#print axioms sq_both
#print axioms sq_transfer
#print axioms sq_product
#print axioms sq_units
#print axioms sq_test
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
