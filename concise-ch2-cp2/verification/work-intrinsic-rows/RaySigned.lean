import RayRetain

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}

open NativeIncidencePlane (Same)
open Release
variable {r₁ r₂ q s : X}


/-- The negative table is reconstructed by the original return.
    Its ordinary pole convention is kept. -/
theorem partner_from_return (r : ReturnsAt K e f o) :
    Partners K (Dual (Links K) e false) e f o := by
  obtain ⟨p,anc,ab,k⟩ := datum_iff.mp r.datum
  exact partners_iff.mpr ⟨p,anc,ab,k,(datum_links r.datum).dual e false⟩

/-- Hold one value through the compact half-turn and read it a third
    time after the signed transfer on the same direction. The compact
    and negative diagonal labels must agree. -/
theorem signed_retention (r : ReturnsAt K e f o) (ww : K w w d) (ne : d ≠ e) :
    (let Q := Links K
     ∃ x y z u v t a, K x x d ∧ UnitInterior Q y ∧ Dual Q e false y y d ∧
       Aligned Q x y ∧ Cycle.Exchange Q e f x z ∧ HalfTurn Q x u ∧
       Cycle.Exchange Q e f y v ∧ Cycle.Plane Q e f o y t ∧
       K x z a ∧ K u z a ∧ Dual Q e false t v a) ↔ CentreRoots K := by
  have p := r.spine
  constructor
  · rintro ⟨x,y,z,u,v,t,a,xx,inside,yy,al,s,half,sy,ty,old,kept,neg⟩
    have eq := retain_half r s half old kept
    subst a
    have nx : ¬ Origin (Links K) x := fun ox => ne ((Temperature.ball_compact_unit r xx).mpr ox)
    have ny : ¬ Origin (Links K) y := by
      intro oy
      obtain ⟨b,c,back,bb⟩ := Temperature.ball_reverse r inside yy
      have ob : Origin (Links K) b := by
        have h := p.pin oy
        subst y
        exact (padded_scale p back).symm ▸ p.origin
      exact ne ((Temperature.ball_compact_unit r bb).mpr ob)
    obtain ⟨_,sc⟩ := along_scale p nx al
    exact (cell_selection r).mp ⟨y,t,v,ny,sy,ty,along_exchange r s sy sc old,
      (signed_product r sy ty).mp neg⟩
  intro roots
  obtain ⟨x,b,z,xx,s,t,old,k⟩ := joint_radius r roots ww
  obtain ⟨y,_,_,_,_,_,_,_,_,_,_,_,_,_,_,sc,_,inside,yy,_⟩ :=
    Temperature.ball_coordinates r xx
  obtain ⟨u,bu⟩ := plane_total p b
  have half := (plane_square p x u).mp ⟨_,t,bu⟩
  obtain ⟨v,sy⟩ := exchange_total p y
  obtain ⟨c,ty⟩ := plane_total p y
  have neg := (signed_product r sy ty).mpr (along_product r s sy t ty sc k)
  have h := (unit_iff_perp r (x:=x) (y:=z)
    (fun a => (exchange_adjoint p s s a).mpr)).mp old
  obtain ⟨_,_,l,m,_,moved,row⟩ := sc
  exact ⟨x,y,z,u,v,c,e,xx,inside,yy,⟨l,m.ray moved,row⟩,s,half,sy,ty,old,
    Range.copy_entry r (r.1.1 z) (pair_zero_left p z) (half_perp p half h),neg⟩

#print axioms partner_from_return
#print axioms signed_retention
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RayCycle
