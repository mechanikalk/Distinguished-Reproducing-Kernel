import ReturnSubplaneBase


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
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

/-- The complex comparison includes the original graph on real scalars. -/
theorem gp_lift_includes (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) (xx : T x x') :
    cx_lift Q e f i R E F I T x x' :=
  ⟨x,o,x',O,cx_embed s.1.spine (cx_live s.1.spine ph).1 (cb_real s (m.1 xx).1),
    cx_embed t.1.spine (cx_live t.1.spine pk).1 (cb_real t (m.1 xx).2),
    xx,(ge_match_unit s t m).2⟩

theorem gp_lift_phase (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) :
    cx_lift Q e f i R E F I T i I :=
  ⟨o,e,O,E,cx_axis_i s.1.spine (cx_live s.1.spine ph).1,
    cx_axis_i t.1.spine (cx_live t.1.spine pk).1,
    (ge_match_unit s t m).2,(ge_match_unit s t m).1⟩

/-- The four intermediate products of coefficients are constructible.
    This permits transport in either direction even if the comparison
    omits some fixed scalars. -/
theorem gp_lift_coeff (m : ge_match Q e f o R E F O T)
    (ta : T a a') (tb : T b b') (tc : T c c') (td : T d d') (tu : T u u') (tv : T v v')
    (h : CartesianProduct Q e f a b c d u v) :
    CartesianProduct R E F a' b' c' d' u' v' := by
  have step {x y z : X} {r l : Y} (tx : T x r) (ty : T y l) (k : Times Q e f x y z) :
      ∃ w, T z w ∧ Times R E F r l w := by
    obtain ⟨w,zw⟩ := m.2.1 z (cb_mul (m.1 tx).1 (m.1 ty).1 k)
    exact ⟨w,zw,(m.2.2.2.2 tx ty zw).mp k⟩
  obtain ⟨_,_,_,_,ac,bd,ad,bc,sub,sum⟩ := h
  obtain ⟨_,r,l⟩ := step ta tc ac
  obtain ⟨_,g,j⟩ := step tb td bd
  obtain ⟨_,a1,b1⟩ := step ta td ad
  obtain ⟨_,a2,b2⟩ := step tb tc bc
  exact ⟨_,_,_,_,l,j,b1,b2,(m.2.2.2.1 g tu r).mp sub,(m.2.2.2.1 a1 a2 tv).mp sum⟩

theorem gp_lift_sum (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) :
    ir_carry (cx_lift Q e f i R E F I T) (Plus Q e f) (Plus R E F) := by
  rintro _ _ _ _ _ _ ⟨_,_,_,_,g,g',aa,bb⟩ ⟨_,_,_,_,h,h',cc,dd⟩ ⟨_,_,_,_,l,l',uu,vv⟩
  refine (cx_add s.1.spine (cx_ab s) ph g h l).trans (Iff.trans ?_
    (cx_add t.1.spine (cx_ab t) pk g' h' l').symm)
  exact and_congr (m.2.2.2.1 aa cc uu) (m.2.2.2.1 bb dd vv)

theorem gp_lift_product (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T) :
    ir_carry (cx_lift Q e f i R E F I T) (Times Q e f) (Times R E F) := by
  rintro _ _ _ _ _ _ ⟨_,_,_,_,g,g',aa,bb⟩ ⟨_,_,_,_,h,h',cc,dd⟩ ⟨_,_,_,_,l,l',uu,vv⟩
  refine (cx_mul s.1.spine (cx_ab s) ph g h l).trans (Iff.trans ?_
    (cx_mul t.1.spine (cx_ab t) pk g' h' l').symm)
  exact ⟨gp_lift_coeff m aa bb cc dd uu vv,
    gp_lift_coeff (cx_reverse m) aa bb cc dd uu vv⟩

/-- The trace x + x* is twice the real coefficient. The doubled
    coefficient belongs to the comparison, so the adjoint transports. -/
theorem gp_lift_star (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T)
    (hx : cx_lift Q e f i R E F I T x x') (hy : cx_lift Q e f i R E F I T y y')
    (k : Adjoint Q e f x y) : Adjoint R E F x' y' := by
  obtain ⟨a,_,c,_,g,g',ac,_⟩ := id hx
  obtain ⟨z,aa,xy⟩ := (cx_trace s.1.spine (cx_ab s) ph g).mp k
  have ca := (m.1 ac).1
  obtain ⟨w,zw⟩ := m.2.1 z (cb_add ca ca aa)
  exact (cx_trace t.1.spine (cx_ab t) pk g').mpr
    ⟨w,(m.2.2.2.1 ac ac zw).mp aa,
      (gp_lift_sum s t ph pk m hx hy (gp_lift_includes s t ph pk m zw)).mp xy⟩

theorem gp_lift_single (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (m : ge_match Q e f o R E F O T)
    (hx : cx_lift Q e f i R E F I T x x') (hy : cx_lift Q e f i R E F I T x y') :
    x' = y' := by
  have ee := gp_lift_includes s t ph pk m (ge_match_unit s t m).1
  obtain ⟨_,_,_,_,g,g',_⟩ := id hx
  exact t.1.spine.incidence.rays.single (t.1.spine.unit_left g'.radial)
    ((gp_lift_product s t ph pk m ee hx hy).mp (s.1.spine.unit_left g.radial))

/-- Both real coordinates of a source scalar are generated, hence each
    can be sent to the target. No exhaustiveness of the target is used. -/
theorem gp_lift_total (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (g : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T)
    (rx : Radial Q e x) : ∃ y, cx_lift Q e f i R E F I T x y := by
  obtain ⟨a,b,u⟩ := cartesian_exists s.1.spine (cx_ab s) ph rx
  obtain ⟨c,ac⟩ := m.2.1 a (g a u.realPart)
  obtain ⟨d,bd⟩ := m.2.1 b (g b u.imagPart)
  obtain ⟨y,v,_⟩ := cartesian_point t.1.spine (cx_live t.1.spine pk).1
    (cb_real t (m.1 ac).2) (cb_real t (m.1 bd).2)
  exact ⟨y,a,b,c,d,u,v,ac,bd⟩

theorem gp_lift_start (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (g : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T) :
    gp_axis Q e f R E F (cx_lift Q e f i R E F I T) := by
  refine ⟨⟨?_,fun _ => gp_lift_total s t ph pk g m,fun _ i => i,
    gp_lift_sum s t ph pk m,gp_lift_product s t ph pk m⟩,?_,?_,
    gp_lift_includes s t ph pk m (ge_match_unit s t m).1,
    fun a b => gp_lift_single s t ph pk m a b,?_⟩
  · rintro x y h
    obtain ⟨_,_,_,_,u,_,_⟩ := id h
    exact ⟨u.radial,x,h⟩
  · rintro _ _ ⟨_,_,_,_,_,v,_⟩
    exact v.radial
  · exact fun x y => ⟨gp_lift_star s t ph pk m x y,
      gp_lift_star t s pk ph (cx_reverse m) (cx_reflect x) (cx_reflect y)⟩
  exact fun x y => gp_lift_single t s pk ph (cx_reverse m) (cx_reflect x) (cx_reflect y)

/-- The image is exactly the plane of generated coefficient pairs.
    The converse constructs a preimage from the two real preimages. -/
theorem gp_lift_range (s : Start Q e f o) (ph : AxialPhase Q e f o i)
    (m : ge_match Q e f o R E F O T) (y : Y) :
    (∃ x, cx_lift Q e f i R E F I T x y) ↔
      ∃ a b, Cartesian R E F I y a b ∧ cb_constructible R E F O a ∧
        cb_constructible R E F O b := by
  constructor
  · rintro ⟨_,_,_,a,b,_,v,ac,bd⟩
    exact ⟨a,b,v,(m.1 ac).2,(m.1 bd).2⟩
  rintro ⟨a,b,v,ca,cb⟩
  obtain ⟨u,ua⟩ := m.2.2.1 a ca
  obtain ⟨w,wb⟩ := m.2.2.1 b cb
  obtain ⟨x,g,_⟩ := cartesian_point s.1.spine (cx_live s.1.spine ph).1
    (cb_real s (m.1 ua).1) (cb_real s (m.1 wb).1)
  exact ⟨x,u,w,a,b,g,v,ua,wb⟩

/-- On fixed target scalars, membership in the image is exactly
    constructibility, without needing to display any coordinates. -/
theorem gp_lift_fixed_image (s : Start Q e f o) (t : Start R E F O)
    (ph : AxialPhase Q e f o i) (pk : AxialPhase R E F O I)
    (g : ge_exhaustive Q e f o) (m : ge_match Q e f o R E F O T)
    (fy : Adjoint R E F y' y') :
    (∃ x, cx_lift Q e f i R E F I T x y') ↔ cb_constructible R E F O y' := by
  constructor
  · rintro ⟨x,hx⟩
    have ax := gp_lift_start s t ph pk g m
    obtain ⟨z,xz⟩ := m.2.1 x (g x ((gp_star ax hx hx).mpr fy))
    have eq := gp_single ax (gp_lift_includes s t ph pk m xz) hx
    exact eq ▸ (m.1 xz).2
  intro cy
  obtain ⟨x,xy⟩ := m.2.2.1 y' cy
  exact ⟨x,gp_lift_includes s t ph pk m xy⟩

#print axioms gp_lift_includes
#print axioms gp_lift_phase
#print axioms gp_lift_coeff
#print axioms gp_lift_sum
#print axioms gp_lift_product
#print axioms gp_lift_star
#print axioms gp_lift_single
#print axioms gp_lift_total
#print axioms gp_lift_start
#print axioms gp_lift_range
#print axioms gp_lift_fixed_image
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
