import PositiveBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j k x y z a b d w u v t : X} {U : X → X → Prop}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
open NativeIncidencePlane (Opposite Inverse)

/-- A bounded fixed scalar has a sign if its reciprocal is reached by
    a printed script. Only one sample of that script is required. -/
theorem positive_region_sample (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Mobile Q e f i) (turn : Basis.Turning Q e f i)
    (prg : Flow.Printed Q e i U) (samples : Readings.Samples Q e U)
    (lim : Flow.End Q e U k) (hx : Adjoint Q e f x x) (inv : Inverse Q e f x k)
    (fx : Continuity.Finite Q e f x) : NormSign Q e f x := by
  have comm : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  obtain ⟨_,pb,bx⟩ := fx
  obtain ⟨_,pa,half⟩ := pos_half m (pos_unit m)
  obtain ⟨_,pr,br⟩ := pos_div m pb pa
  obtain ⟨n,mn,test⟩ := take_sample m (at_end lim pr)
  obtain ⟨s,us⟩ := samples n mn
  obtain ⟨_,_,_,_,read⟩ := prg
  obtain ⟨_,_,val⟩ := (read n s).mp us
  have hs := site_iff_expr.mpr ⟨_,val⟩
  have rs := finite_axis (site_finite m turn hs)
  obtain ⟨_,sd,bd⟩ := (ball_iff m rs pr).mp (ball_reverse m pr (test s us))
  obtain ⟨_,xd⟩ := p.product hx.1 ((m.panel.plus_iff _ _ _).mpr sd).2.1
  obtain ⟨_,_,hw,nw,le⟩ := norm_bound p anc comm (bound_mul m bx bd xd br)
  obtain ⟨_,adj⟩ := adjoint_exists p rs
  obtain ⟨_,tr⟩ := m.panel.moves.sum_exists p.origin rs adj.1
  obtain ⟨_,xs⟩ := p.product hx.1 rs
  obtain ⟨_,xv⟩ := p.product hx.1 adj.1
  obtain ⟨_,add,sh,nh⟩ := norm_trace p anc (hx.product p adj xs (comm xv)) hw
    (p.left_dist sd xs xd inv) nw le (norm_represented p anc (pos_rep m pa))
    (pos_nonzero m pa) half
  obtain ⟨_,mul⟩ := p.product hx.1 tr.1
  have eq := m.panel.moves.single p.origin (p.left_dist tr xs xv mul) add
  have ratio := norm_ratio_trace p anc m turn (site_ratio_pair m turn hs) adj tr
  exact norm_multiplier p anc comm m ratio (eq ▸ mul) sh nh

/-- On the polar edge through x, either endpoint may be reported.
    Whichever is reported, one scalar bound suffices to read the sign. -/
theorem positive_region_contact (p : Spine Q e f o) (anc : Anchor Q e)
    (m : Mobile Q e f i) (hx : Adjoint Q e f x x)
    (seen : ∀ k, Radial Q e k → Q x k →
      ∃ j U, Generator Q e j ∧ Flow.Printed Q e j U ∧ Flow.FastGraph Q e U ∧
        (Intersects Q e U x ∨ Intersects Q e U k)) :
    ∃ z, Radial Q e z ∧ (Continuity.Finite Q e f z → NormSign Q e f x) := by
  rcases p.split hx.1 with zero|nx
  · exact ⟨x,hx.1,fun _ => norm_zero p zero⟩
  obtain ⟨y,k,neg,hy,yk,edge⟩ := norm_mate p anc m hx nx
  obtain ⟨j,U,gen,prg,fast,hit⟩ := seen k (product_axes yk).2 edge
  have turn := (generator_iff m).mp gen
  have basic : Basis.Basic Q e f j :=
    ⟨turn.panel,turn.panel.no_return (Polar.clean p anc),turn.turn⟩
  have samples := Readings.printed_samples basic prg
  rcases hit with hit|hit
  · obtain ⟨v,rv,_,xv,vx,_⟩ := p.two_sided_inverse hx.1 nx
    obtain ⟨_,adj⟩ := adjoint_exists p rv
    have hv : Adjoint Q e f v v := p.cancel_right nx (hx.inverse p adj xv) vx ▸ adj
    have comm : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
    refine ⟨v,rv,fun fv => ?_⟩
    rcases positive_region_sample p anc (on_turn m turn) turn prg samples
        (Common.script_end m samples fast hit) hv vx fv with sv|⟨_,va,sa⟩
    · exact .inl (square_inverse p (unit_central comm) sv vx)
    exact .inr ⟨y,neg,square_inverse p (unit_central comm) sa
      (Direction.opposite_product m.panel va neg vx)⟩
  refine ⟨y,hy.1,fun fy => ?_⟩
  rcases positive_region_sample p anc (on_turn m turn) turn prg samples
      (Common.script_end m samples fast hit) hy yk fy with sy|⟨_,ya,sa⟩
  · exact .inr ⟨y,neg,sy⟩
  exact .inl (sr_opp_unique m ya (sr_opp_flip m neg) ▸ sa)

#print axioms positive_region_sample
#print axioms positive_region_contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
