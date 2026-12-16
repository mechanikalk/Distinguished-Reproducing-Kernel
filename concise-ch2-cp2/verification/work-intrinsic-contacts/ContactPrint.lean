import ReadingEntry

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

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

open NativeIncidenceDiagram (Relabel)

/- The scalar graphs are intrinsic to the marked ray. A relabelling fixing
   its unit carries them even when the other frame point is free to move. -/
theorem print_sum (p : Spine Q e f o) (r : Relabel Q Q) (re : r.send e=e)
    (add : Plus Q e f x y z) : Plus Q e f (r.send x) (r.send y) (r.send z) := by
  have plus := p.incidence.projective_plus p.moves
  exact (plus _ _ _).mp ((map_plus r re _ _ _).mp ((plus _ _ _).mpr add))

theorem print_star (h : FactorGeometry Q e f o) (r : Relabel Q Q) (re : r.send e=e)
    (ax : Adjoint Q e f x y) : Adjoint Q e f (r.send x) (r.send y) := by
  have p := h.spine
  have star := (projective_star_iff p).mpr (adjoint_conjugate p h.anchor ax)
  exact (conjugate_iff p h.anchor).mp ((projective_star_iff p).mp (map_star r re star))

theorem print_phase (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (r : Relabel Q Q) (re : r.send e=e) (gi : Generator Q e i) :
    i=r.send i ∨ Adjoint Q e f i (r.send i) := by
  have p := h.spine
  obtain ⟨j,ai,ij,sum⟩ := generator_phase p h.anchor ab gi
  have mul := p.incidence.projective_times p.moves
  have prod := (mul _ _ _).mp ((map_times r re _ _ _).mp ((mul _ _ _).mpr ij))
  have add := print_sum p r re sum
  rw [re] at prod
  rw [p.pin ((r.origin _).mp p.origin)] at add
  exact central_roots p (fun t => ab t)
    ⟨_,_,_,_,ai,print_star h r re ai,ij,prod,sum,add⟩

theorem print_origin (p : Spine Q e f o) (r : Relabel Q Q) (hx : Origin Q x) :
    r.send x=x := (p.pin ((r.origin _).mp hx)).trans (p.pin hx).symm

/- Two radial neighbours of one point coincide by the definition of a ray. -/
theorem print_neighbour (p : Spine Q e f o) (rx : Radial Q e x) (ry : Radial Q e y)
    (xt : Q x t) (yt : Q y t) : x=y :=
  ((p.pencil rx (fun z => z t xt) y).mpr ry).resolve_right (fun no => no ⟨t,xt,yt⟩)

theorem print_mate_star (p : Spine Q e f o) (ab : Abelian Q e f)
    (r : Relabel Q Q) (re : r.send e=e) (ay : Adjoint Q e f y (r.send y))
    (m : Mate Q e y z) : Adjoint Q e f z (r.send z) := by
  rcases m.2.2 with hz|edge
  · rw [print_origin p r hz.2,p.pin hz.2]
    exact adjoint_zero p
  obtain ⟨w,az⟩ := adjoint_exists p m.2.1
  have hit := ((adjoint_motion p az).respects p ab (adjoint_motion p ay)).mp (p.symmetric edge)
  have sent := (r.respects _ _).mp (p.symmetric edge)
  exact print_neighbour p az.1 ((map_radial r re _).mp m.2.1) hit sent ▸ az

theorem print_expr_same (p : Spine Q e f o) (r : Relabel Q Q) (re : r.send e=e)
    (fi : i=r.send i) (c : Expr) (x : X) (v : c.Value Q e i x) : r.send x=x := by
  induction c generalizing x with
  | zero => exact print_origin p r v
  | unit =>
    change x=e at v
    exact v.symm ▸ re
  | imag =>
    change x=i at v
    exact v.symm ▸ fi.symm
  | shift a b ha hb =>
    obtain ⟨u,y,va,vb,z,m,add⟩ := v
    have fy := hb y vb
    have fz : r.send z=z := by
      rcases m.2.2 with hz|edge
      · exact print_origin p r hz.2
      have sent := (r.respects _ _).mp (p.symmetric edge)
      rw [fy] at sent
      exact print_neighbour p ((map_radial r re _).mp m.2.1) m.2.1 sent (p.symmetric edge)
    have sum := (p.incidence.projective_plus p.moves _ _ _).mp add
    have sent := print_sum p r re sum
    rw [ha u va,fz] at sent
    exact p.incidence.single p.moves sent sum

theorem print_expr_star (p : Spine Q e f o) (ab : Abelian Q e f)
    (r : Relabel Q Q) (re : r.send e=e) (ai : Adjoint Q e f i (r.send i))
    (c : Expr) (x : X) (v : c.Value Q e i x) : Adjoint Q e f x (r.send x) := by
  induction c generalizing x with
  | zero =>
    rw [print_origin p r v,p.pin v]
    exact adjoint_zero p
  | unit =>
    change x=e at v
    rw [v,re]
    exact adjoint_unit p
  | imag =>
    change x=i at v
    exact v.symm ▸ ai
  | shift a b ha hb =>
    obtain ⟨u,y,va,vb,z,m,add⟩ := v
    have az := print_mate_star p ab r re (hb y vb) m
    have sum := (p.incidence.projective_plus p.moves _ _ _).mp add
    exact (ha u va).add p az sum (print_sum p r re sum)

/- One and the same branch applies to every expression at the generator. -/
theorem print_branch (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (r : Relabel Q Q) (re : r.send e=e) (gi : Generator Q e i) :
    (∀ (c : Expr) x, c.Value Q e i x → r.send x=x) ∨
    (∀ (c : Expr) x, c.Value Q e i x → Adjoint Q e f x (r.send x)) :=
  (print_phase h ab r re gi).imp (fun fi => print_expr_same h.spine r re fi)
    (fun ai => print_expr_star h.spine ab r re ai)

theorem printed_unit_fixed (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (r : Relabel Q Q) (re : r.send e=e)
    (gi : Generator Q e i) (pr : Flow.Printed Q e i U) (ux : U t x)
    (xa : Readings.Reading A x a) : r.send a=a := by
  have p := h.spine
  obtain ⟨_,_,_,read,act⟩ := pr
  obtain ⟨y,_,val⟩ := (act t x).mp ux
  have trace := (Readings.reading_iff h g).mp xa
  obtain ⟨u,v,adj,sum,double⟩ := id trace
  have moved : HalfTrace Q e f (r.send x) (r.send a) :=
    ⟨_,_,print_star h r re adj,print_sum p r re sum,print_sum p r re double⟩
  apply moved.unique p
  rcases print_branch h ab r re gi with same|star
  · rw [same (read y) x val]
    exact trace
  rw [adjoint_unique p (star (read y) x val) adj]
  exact ⟨x,v,adj.reverse p,(Seed.moves p.incidence p.moves).commute p.origin sum,double⟩

theorem printed_fixed (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (g : RowGraph Q e f o A) (r : Relabel Q Q) (re : r.send e=e) (_rf : r.send f=f)
    (gi : Generator Q e i) (pr : Flow.Printed Q e i U) (ux : U t x)
    (xa : Readings.Reading A x a) : r.send a=a :=
  printed_unit_fixed h ab g r re gi pr ux xa

#print axioms print_sum
#print axioms print_star
#print axioms print_phase
#print axioms print_origin
#print axioms print_neighbour
#print axioms print_mate_star
#print axioms print_expr_same
#print axioms print_expr_star
#print axioms print_branch
#print axioms printed_unit_fixed
#print axioms printed_fixed
end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
