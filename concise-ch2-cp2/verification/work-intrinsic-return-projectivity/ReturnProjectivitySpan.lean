import ReturnProjectivityBase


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

/-- Moving a live direction onto the first axis and pulling the second
    axis back produces a probe whose zero class is that direction. -/
theorem pj_annihilator (p : Spine Q e f o) (ny : ¬ Origin Q y) :
    ∃ w, Projective.pairing Q e y w o ∧
      ∀ u, Projective.pairing Q e u w o → Aligned Q y u := by
  obtain ⟨_,a,m,ya,ra⟩ := p.orbits.transitive y
  obtain ⟨w,wf⟩ := m.right f
  obtain ⟨_,g,ef,_⟩ := p.exchange
  have nw : ¬ Origin Q w := fun hw => p.unit ((g.origin ef).mpr ((m.origin wf).mp hw))
  have na : ¬ Origin Q a := fun ha => ny ((m.origin ya).mpr ha)
  have hit := m.flip.same wf (p.bridge_pin m.flip) ya ((p.low a).mp ra)
  refine ⟨w,silent_pair p (fun t rt h => p.origin _ ((hit t rt).mpr h)),?_⟩
  intro u uw
  have quiet := (silent_iff p nw).mpr uw
  have row : Same Q w o u :=
    fun t rt => ⟨fun h => (p.origin t h).elim,fun h => (quiet t rt h).elim⟩
  obtain ⟨b,ub⟩ := m.left u
  have rb := (p.low b).mpr (m.same wf (p.bridge_pin m) ub row)
  exact four_aligned m.flip ya ub ⟨_,(p.pencil ra na b).mpr rb,fun _ => Iff.rfl⟩

/-- A probe annihilating y reads x nontrivially whenever x and y have
    different directions. -/
theorem pj_probe (p : Spine Q e f o) (ny : ¬ Origin Q y) (dif : ¬ Aligned Q x y) :
    ∃ w k, Projective.pairing Q e y w o ∧ Projective.pairing Q e x w k ∧
      ¬ Origin Q k ∧ ∀ u, Projective.pairing Q e u w o → Aligned Q y u := by
  obtain ⟨w,yw,ker⟩ := pj_annihilator p ny
  obtain ⟨k,_,xw,_⟩ := pair_value p x w
  exact ⟨w,k,yw,xw,fun nk => dif (total_aligned_flip (ker x (p.pin nk ▸ xw))),ker⟩

/-- Read the first coefficient by division. Subtract that multiple of x
    and use the zero class of the same probe for the second coefficient. -/
theorem pj_span (p : Spine Q e f o) (_nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (dif : ¬ Aligned Q x y) (z : X) :
    ∃ a b u v, ProjectiveScale Q e a x u ∧ ProjectiveScale Q e b y v ∧
      IntrinsicSum Q u v z := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨w,k,_,xw,nk,ker⟩ := pj_probe p ny dif
  obtain ⟨_,_,zw,_⟩ := pair_value p z w
  obtain ⟨a,ra,ak,_⟩ := p.divide_right xw.1 nk zw.1
  obtain ⟨u,ax⟩ := scale_full p ra x
  have uw := scale_pairing_left p ax xw ak
  obtain ⟨v,uv⟩ := gap_displace p z u
  obtain ⟨j,_,vw,_⟩ := pair_value p v w
  obtain ⟨_,ij⟩ := op.sum_exists p.origin uw.1 vw.1
  obtain rfl := pair_unique p (add_first p uv uw vw ij) zw
  have zero := op.cancel p.origin ij (op.plus_zero uw.1 p.origin)
  obtain ⟨t,rt,row⟩ := ker v (zero ▸ vw)
  obtain ⟨b,rb,_,l,h,he,hy,tl⟩ := radial_scale p ny rt
  exact ⟨a,b,u,v,ax,⟨rb,_,l,h,he,hy,fun i => (tl i).trans (row i)⟩,uv⟩

/-- The two annihilating probes recover the two coefficients separately. -/
theorem pj_span_unique (p : Spine Q e f o) (nx : ¬ Origin Q x) (ny : ¬ Origin Q y)
    (dif : ¬ Aligned Q x y) (ax : ProjectiveScale Q e a x u)
    (byv : ProjectiveScale Q e b y v) (uv : IntrinsicSum Q u v z)
    (cx : ProjectiveScale Q e c x s) (dy : ProjectiveScale Q e d y t)
    (st : IntrinsicSum Q s t z) : a=c ∧ b=d := by
  have op := Seed.moves p.incidence p.moves
  constructor
  · obtain ⟨_,_,yw,xw,nk,_⟩ := pj_probe p ny dif
    obtain ⟨_,ak⟩ := p.product ax.1 xw.1
    obtain ⟨_,ck⟩ := p.product cx.1 xw.1
    have left := add_first p uv (scale_pairing_left p ax xw ak)
      (scale_pairing_left p byv yw (p.times_zero_right byv.1))
      (op.plus_zero (product_axis ak) p.origin)
    have right := add_first p st (scale_pairing_left p cx xw ck)
      (scale_pairing_left p dy yw (p.times_zero_right dy.1))
      (op.plus_zero (product_axis ck) p.origin)
    obtain rfl := pair_unique p left right
    exact p.cancel_right nk ak ck
  obtain ⟨_,_,xw,yw,nk,_⟩ := pj_probe p nx (fun h => dif (total_aligned_flip h))
  obtain ⟨_,bk⟩ := p.product byv.1 yw.1
  obtain ⟨_,dk⟩ := p.product dy.1 yw.1
  have left := add_first p uv (scale_pairing_left p ax xw (p.times_zero_right ax.1))
    (scale_pairing_left p byv yw bk)
    (op.commute p.origin (op.plus_zero (product_axis bk) p.origin))
  have right := add_first p st (scale_pairing_left p cx xw (p.times_zero_right cx.1))
    (scale_pairing_left p dy yw dk)
    (op.commute p.origin (op.plus_zero (product_axis dk) p.origin))
  obtain rfl := pair_unique p left right
  exact p.cancel_right nk bk dk

#print axioms pj_annihilator
#print axioms pj_probe
#print axioms pj_span
#print axioms pj_span_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
