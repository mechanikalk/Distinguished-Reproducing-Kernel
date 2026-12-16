import CrossLift
import CrossAxis
import CrossMeet
import CrossMid

/- Two chords with the same axial midpoint. A second intersection
   returns that midpoint. Equal chord rows and parallel endpoints
   are handled by the diagonal and empty cases respectively. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

theorem crossing_vertical (h : Three Q e f i) (opp : Opposite Q e f e j)
    (nu : ¬ Origin Q u) (ga : Grid Q e f u e a) (gd : Grid Q e f u j d)
    (as' : Q a s) (ds : Q d s) : Radial Q e s := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,_,gs⟩ := p.grid.cover s
  rcases p.origin_split r gs.2.1 with ov|nv
  · exact (p.grid.strip _ _ _ ov gs).symm ▸ gs.1
  obtain rfl := p.column_height r pr h.no_box gs nv ga gd nu as' ds
  obtain ⟨_,o,plus⟩ := opp
  exact (h.two_nonzero plus o).elim

theorem crossing_recover (h : Three Q e f i) (op : CrossAt Q s t w)
    (rz : Radial Q e z) (sz : Q s z) (tz : Q t z)
    (same : s=t → Radial Q e s) : w=z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  apply p.grid.strip _ _ _ ho
  refine p.replace_grid r ?_ (p.on_axis rz ho)
  intro bad
  have ne : s ≠ t := by
    intro eq
    have rs := same eq
    subst t
    exact bad (polar_single h rs rz (op.mate h rs).2.1 sz (op.1 _ sz sz).1)
  exact bad (p.grid.strip _ _ _ ho (op.grid_of_hits h ne sz tz (p.on_axis rz ho))).symm

theorem crossing_chords (h : Three Q e f i) (l : CrossAt Q a b s)
    (m : CrossAt Q c d t) (op : CrossAt Q s t w)
    (opp : Opposite Q e f e j) (nx : ¬ Origin Q x)
    (dx : Plus Q e f x x u) (dy : Plus Q e f y y v) (sum : Plus Q e f x y z)
    (ga : Grid Q e f u e a) (gb : Grid Q e f v j b)
    (gc : Grid Q e f v e c) (gd : Grid Q e f u j d) : w=z := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  rcases p.origin_split r sum.1 with oz|nz
  · have dead := l.2.1
      (fun t ac bc => oz t (crossing_mid h opp dx dy sum ga gb ac bc))
    exact p.zero_unique (op.2.1 (fun t hit => (dead t hit).elim)) oz
  obtain ⟨_,ho⟩ := r.origin
  have rev := p.commute ho sum
  obtain ⟨_,ac,bc⟩ := crossing_meet h opp dx dy sum ga gb nz
  obtain ⟨_,ca,da⟩ := crossing_meet h opp dy dx rev gc gd nz
  obtain ⟨ax,bx⟩ := l.1 _ ac bc
  obtain ⟨cy,dy'⟩ := m.1 _ ca da
  have first := crossing_mid h opp dx dy sum ga gb ax bx
  have second := crossing_mid h opp dy dx rev gc gd cy dy'
  exact crossing_recover h op sum.1 ((h.symmetric _ _).mp first) ((h.symmetric _ _).mp second)
    (fun eq => crossing_vertical h opp (cross_double_live h nx dx) ga gd ax (eq.symm ▸ dy'))

#print axioms crossing_vertical
#print axioms crossing_recover
#print axioms crossing_chords
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
