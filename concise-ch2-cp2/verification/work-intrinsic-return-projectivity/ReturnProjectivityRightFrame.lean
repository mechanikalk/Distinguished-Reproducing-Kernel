import ReturnProjectivityRight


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

/-- A normalised column has nonzero first coordinate. -/
theorem pj_right_live (p : Spine Q e f o) (gx : Grid Q e f e b x) : ¬ Origin Q x := by
  intro ho
  obtain rfl := p.pin ho
  have eq := (p.incidence.coords p.moves gx (p.row_zero (zero_axis p.origin))
    (fun _ => Iff.rfl)).1
  exact p.unit (eq.symm ▸ p.origin)

/-- A right multiplication always fixes the directions (1,0), (0,1),
    (1,1). The three-direction condition therefore applies to it. -/
theorem pj_right_all (p : Spine Q e f o) (h : pj_three Q)
    (ra : Radial Q e a) (na : ¬ Origin Q a) : ∀ w, pj_fixes Q (RightScale Q e f a) w := by
  obtain ⟨_,pair⟩ := pj_right_pair p ra na
  obtain ⟨z,gz⟩ := p.incidence.make p.moves (.inl rfl) (.inl rfl)
  have gf := p.incidence.mark p.origin
  refine h _ _ pair e f z p.unit p.upright (pj_right_live p gz) ?_ ?_ ?_ ?_ ?_ ?_
  · intro ef
    exact p.upright ((p.silent ((p.aligned_axis f).mp ef) p.high).symm ▸ p.origin)
  · intro ez
    have rz := (p.aligned_axis z).mp ez
    have eq := (p.incidence.coords p.moves gz (p.row_zero rz) (fun _ => Iff.rfl)).2
    exact p.unit (eq.symm ▸ p.origin)
  · intro fz
    exact p.live (fun t rt => (((p.vertical z).mpr fz) t rt).trans (gz.2.2.1 t rt).symm)
  · exact ⟨a,RightScale.axis p (p.unit_left ra),(p.aligned_axis a).mpr ra⟩
  · obtain ⟨u,gu⟩ := p.incidence.make p.moves (zero_axis p.origin) ra
    exact ⟨u,⟨_,_,_,_,gf,p.times_zero_left ra,p.unit_left ra,gu⟩,
      dr_align p gf gu (p.times_zero_right ra) (p.unit_right ra)⟩
  · obtain ⟨u,gu⟩ := p.incidence.make p.moves ra ra
    exact ⟨u,⟨_,_,_,_,gz,p.unit_left ra,p.unit_left ra,gu⟩,
      dr_align p gz gu (p.unit_right ra) (p.unit_right ra)⟩

/-- On (1,b), a fixed direction identifies the right action (a,ba)
    with the left dilation (a,ab). This compares the two orders. -/
theorem pj_commutative (p : Spine Q e f o) (h : pj_three Q) : Abelian Q e f := by
  intro a b c ab
  obtain ⟨ra,rb⟩ := product_axes ab
  rcases p.split ra with ha|na
  · obtain rfl := p.pin ha
    obtain rfl := p.incidence.rays.single ab (p.times_zero_left rb)
    exact p.times_zero_right rb
  obtain ⟨x,gx⟩ := p.incidence.make p.moves (.inl rfl) rb
  obtain ⟨u,⟨_,_,_,_,gx',ea,ba,gu⟩,t,rt,tu⟩ := pj_right_all p h ra na x
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gx' (fun _ => Iff.rfl)
  obtain rfl := p.incidence.rays.single ea (p.unit_left ra)
  obtain ⟨k,sc⟩ := radial_scale p (pj_right_live p gx) rt
  obtain ⟨_,_,ke,kb,gt⟩ := scaled_axes p gx sc
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gt gu tu
  obtain rfl := p.incidence.rays.single ke (p.unit_right sc.1)
  exact p.incidence.rays.single kb ab ▸ ba

#print axioms pj_right_live
#print axioms pj_right_all
#print axioms pj_commutative
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
