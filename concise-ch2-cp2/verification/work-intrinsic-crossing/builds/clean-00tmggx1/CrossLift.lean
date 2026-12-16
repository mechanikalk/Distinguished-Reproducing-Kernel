import CrossBase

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

variable {B : X → X → X}
variable {g d : X}

/- No box fixes each axial label of a crossing. This argument only
   needs stability on the marked radial, even when grid points repeat. -/
theorem CrossAt.grid_of_hits (h : Three Q e f i) (b : CrossAt Q x y w)
    (ne : x ≠ y) (xz : Q x z) (yz : Q y z) (gz : Grid Q e f u v z) :
    Grid Q e f u v (w) := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨xb,yb⟩ := b.1 _ xz yz
  have same : ¬ z ≠ w := fun bad => h.no_box ⟨x,y,z,w,ne,bad,xz,yz,xb,yb⟩
  obtain ⟨j,k,s⟩ := p.grid.cover (w)
  have a : u=j := p.axis_stable r gz.1 s.1
    (fun bad => same (fun eq => bad (p.point_labels r (eq ▸ gz) s).1))
  have c : v=k := p.axis_stable r gz.2.1 s.2.1
    (fun bad => same (fun eq => bad (p.point_labels r (eq ▸ gz) s).2))
  exact a.symm ▸ c.symm ▸ s

/- The first crossing has horizontal coordinate the radial neighbour
   of x. A second crossing at the same signed height doubles x. -/
theorem crossing_lift (h : Three Q e f i) (b : CrossAt Q x g y) (c : CrossAt Q y g z)
    (rx : Radial Q e x) (nx : ¬ Origin Q x) (dbl : Plus Q e f x x u)
    (ho : Origin Q o) (gg : Grid Q e f o a g) (edge : Q d a)
    (sgn : d=e ∨ Opposite Q e f e d) : Grid Q e f u d z := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  have norm : ∃ y, Conjugate Q e f d y ∧ Times Q e f d y e := by
    have one := p.one_times (show Radial Q e e from .inl rfl)
    rcases sgn with rfl|neg
    · exact ⟨_,p.conj_unit r,one⟩
    · obtain ⟨_,hz,plus⟩ := id neg
      obtain ⟨_,star⟩ := p.conjugate_exists r ((p.vertical hz).mpr plus).axes.2.1
      exact ⟨_,star,Direction.opposite_product (panel_of_three h) neg
        ((p.conj_opposite r (p.conj_unit r) star).mp neg) one⟩
  obtain ⟨_,cd,unit⟩ := norm
  have vert {s t : X} (gs : Grid Q e f s d t) : Q g t := by
    obtain ⟨_,gt⟩ := p.make d s cd.1 gs.1
    exact (h.symmetric _ _).mp ((p.grid.vertical_probe gs gt ho (p.on_axis gg.2.1 ho) gg).mp edge)
  have diff {s t k : X} (gs : Grid Q e f s k t) (ns : ¬ Origin Q s) : t ≠ g := by
    intro eq
    exact ns ((p.point_labels r (eq ▸ gs) gg).1.symm ▸ ho)
  obtain ⟨m,rm,xm⟩ := p.radial_hit r pr rx nx
  obtain ⟨_,gv⟩ := p.make m d rm cd.1
  have xv := (h.symmetric _ _).mpr ((gv.2.2.1 _ rx).mp ((h.symmetric _ _).mp xm))
  have first := b.grid_of_hits h (diff (p.on_axis rx ho) nx) xv (vert gv) gv
  obtain ⟨_,gw⟩ := p.make u d dbl.1 cd.1
  obtain ⟨_,cm⟩ := p.conjugate_exists r rm
  obtain ⟨n,prod,neg⟩ := (cm.2.2 _ rx).mp xm
  obtain ⟨_,mul⟩ := p.product_exists r pr dbl.1 cm.2.1
  have twice := p.right_dist r pr h.no_box dbl prod prod mul
  obtain ⟨_,sum⟩ := p.sum_exists ho (product_axis mul) (show Radial Q e e from .inl rfl)
  obtain ⟨_,hz,add⟩ := id neg
  have eq := p.add_assoc r pr h.no_box twice (p.commute hz add) sum
    (p.plus_zero (product_axis prod) hz)
  have hit := (h.edge_pairing ⟨_,_,_,_,_,_,_,_,gw,first,cm,cd,mul,unit,eq ▸ sum⟩).mpr neg
  exact c.grid_of_hits h (diff first (fun om => om _ ((h.symmetric _ _).mp xm)))
    ((h.symmetric _ _).mp hit) (vert gw) gw

#print axioms CrossAt.grid_of_hits
#print axioms crossing_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
