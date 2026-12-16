import FrameSummary

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle
open NativeIncidenceDiagram (Area)

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {D H T : X → X → Prop}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

theorem rows_turn_difference (p : Spine Q e f o)
    (rm : Plus Q e f r m o) (sn : Plus Q e f s n o) :
    Plus Q e f s t r ↔ Plus Q e f m t n := by
  have op := Seed.moves p.incidence p.moves
  have flip {a b d : X} (h : Plus Q e f a b d) := op.commute p.origin h
  exact ⟨fun h => cancel_offset p (flip rm) (flip (cancel_offset p (flip sn) h)),
    fun h => cancel_offset p sn (flip (cancel_offset p rm h))⟩

/-- The spatial turn preserves the signed area itself, including on
    degenerate pairs. The two product terms change places and sign. -/
theorem rows_turn_area (p : Spine Q e f o)
    (xu : Cycle.Plane Q e f o x u) (yv : Cycle.Plane Q e f o y v) (t : X) :
    Area Q e f x y t ↔ Area Q e f u v t := by
  obtain ⟨a,b,h,gx,bh,gu⟩ := xu
  obtain ⟨c,d,k,gy,dk,gv⟩ := yv
  obtain ⟨_,ad⟩ := p.product gx.1 gy.2.1
  obtain ⟨_,bc⟩ := p.product gx.2.1 gy.1
  obtain ⟨_,hc⟩ := p.product gu.1 gy.1
  obtain ⟨_,ak⟩ := p.product gx.1 gv.1
  have left := p.left_dist dk ad ak (p.times_zero_right gx.1)
  have right := p.right_dist bh bc hc (p.times_zero_left gy.1)
  exact (area_by_columns p gx gy ad bc t).trans
    ((rows_turn_difference p left right).trans (area_by_columns p gu gv hc ak t).symm)

/-- Exchanging the two axes reverses alternating area. -/
theorem rows_turn_exchange_area (p : Spine Q e f o)
    (xu : Cycle.Exchange Q e f x u) (yv : Cycle.Exchange Q e f y v)
    (opp : Plus Q e f t w o) : Area Q e f x y t ↔ Area Q e f u v w := by
  obtain ⟨_,_,gx,gu⟩ := xu
  obtain ⟨_,_,gy,gv⟩ := yv
  obtain ⟨_,ad⟩ := p.product gx.1 gy.2.1
  obtain ⟨_,bc⟩ := p.product gx.2.1 gy.1
  have op := Seed.moves p.incidence p.moves
  have flip {a b d : X} (h : Plus Q e f a b d) := op.commute p.origin h
  refine (area_by_columns p gx gy ad bc t).trans
    (Iff.trans ?_ (area_by_columns p gu gv bc ad w).symm)
  exact ⟨fun h => flip (cancel_offset p (flip opp) (flip h)),
    fun h => flip (cancel_offset p opp (flip h))⟩

#print axioms rows_turn_difference
#print axioms rows_turn_area
#print axioms rows_turn_exchange_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsTurn
