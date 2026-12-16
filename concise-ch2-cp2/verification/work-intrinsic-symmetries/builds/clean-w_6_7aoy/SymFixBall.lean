import SymAxis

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
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- An incidence correspondence need not choose a representative for
   every point. On the marked axis equal incident rows pin a unique
   output. This suffices to transport an individual ball. -/
theorem bridge_ball (p : Spine Q e f o) (d : Bridge Q Q D) (de : D e e)
    (dx : D x u) (dy : D y v) (da : D a b) (rx : Radial Q e x)
    (h : Flow.Ball Q e x y a) : Flow.Ball Q e u v b := by
  rcases h with rfl|⟨r,k,w,l,diff,nr,nw,add⟩
  · exact .inl (p.axis (push_radial p d de dy rx) (d.same_row dx dy))
  have norm {x z y t} (h : D x y) (j : D z t) :
      Flow.SquareNorm Q e x z ↔ Flow.SquareNorm Q e y t :=
    via_exists d fun dc => and_congr (carry_star p p d de h dc) (carry_times p p d de dc h j)
  obtain ⟨_,dr⟩ := d.left r
  obtain ⟨_,dk⟩ := d.left k
  obtain ⟨_,dw⟩ := d.left w
  obtain ⟨_,dl⟩ := d.left l
  exact .inr ⟨_,_,_,_,(carry_plus p p d de dy dr dx).mp diff,
    (norm dr dk).mp nr,(norm dw dl).mp nw,(carry_plus p p d de dk dl da).mp add⟩

theorem bridge_expression (p : Spine Q e f o) (d : Bridge Q Q D) (de : D e e)
    (di : D i i) (c : Expr) (x : X) (v : c.Value Q e i x) : D x x := by
  induction c generalizing x with
  | zero => exact (p.pin v).symm ▸ p.bridge_pin d
  | unit =>
    change x=e at v
    exact v.symm ▸ de
  | imag =>
    change x=i at v
    exact v.symm ▸ di
  | shift a b ha hb =>
    obtain ⟨u,y,va,vb,z,m,add⟩ := v
    have dy := hb y vb
    have dz : D z z := by
      rcases m.2.2 with hz|edge
      · exact (p.pin hz.2).symm ▸ p.bridge_pin d
      obtain ⟨w,dw⟩ := d.left z
      have zw := print_neighbour p m.2.1 (push_radial p d de dw m.2.1)
        (p.symmetric edge) ((d.edge dw dy).mp (p.symmetric edge))
      exact zw.symm ▸ dw
    obtain ⟨w,dw⟩ := d.left x
    have sum := p.incidence.projective_plus p.moves
    have sent := (carry_plus p p d de (ha u va) dz dw).mp add
    exact p.incidence.single p.moves ((sum _ _ _).mp sent) ((sum _ _ _).mp add) ▸ dw

/- The graph of samples stays literally the same. Only the endpoints
   and intermediate witnesses need be moved by the correspondence. -/
theorem bridge_intersects (p : Spine Q e f o) (d : Bridge Q Q D) (de : D e e)
    (di : D i i) (ri : Radial Q e i) (pr : Flow.Printed Q e i U)
    (dx : D x y) (hit : Intersects Q e U x) : Intersects Q e U y := by
  intro j mj u h
  have ru := ContactsTest.printed_radial p ri pr h
  obtain ⟨_,_,_,read,program⟩ := pr
  obtain ⟨s,_,val⟩ := (program j u).mp h
  have du := bridge_expression p d de di (read s) u val
  obtain ⟨a,v,⟨k,step,inv⟩,uv,vx⟩ := hit _ mj _ h
  have rv : Radial Q e v := by
    rcases uv with eq|⟨_,_,_,_,m,_⟩
    · exact eq ▸ ru
    exact m.1
  obtain ⟨_,da⟩ := d.left a
  obtain ⟨_,dv⟩ := d.left v
  obtain ⟨_,dk⟩ := d.left k
  exact ⟨_,_,⟨_,(carry_plus p p d de (shift_mark p d de mj) de dk).mp step,
    (carry_times p p d de dk da de).mp inv⟩,
    bridge_ball p d de du dv da ru uv,bridge_ball p d de dv dx da rv vx⟩

theorem bridge_generators (d : DualTests Q e f o) (g : Bridge Q Q D) (de : D e e)
    (gi : Generator Q e i) (di : D i i) (gx : Generator Q e x) : D x x := by
  have p := d.1.geometry.spine
  have anc := d.1.geometry.anchor
  have m : Abelian Q e f := fun {_ _ _} h => dilation_order p anc d.2 h
  obtain ⟨j,_,s,all⟩ := phase_pair p anc m (generator_phase p anc m gi)
  rcases (all x).mp ((phase_image_iff p anc).mpr (generator_phase p anc m gx)) with rfl|rfl
  · exact di
  obtain ⟨_,dx⟩ := g.left x
  have plus := p.incidence.projective_plus p.moves
  have sent := (carry_plus p p g de di dx (p.bridge_pin g)).mp ((plus _ _ _).mpr s)
  exact (Seed.moves p.incidence p.moves).cancel p.origin ((plus _ _ _).mp sent) s ▸ dx

#print axioms bridge_ball
#print axioms bridge_expression
#print axioms bridge_intersects
#print axioms bridge_generators
end SymmetryTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
