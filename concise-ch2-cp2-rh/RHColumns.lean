import RHReading
import RHWronskian

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Apply both updates to each reading. The initial columns express the
    unit amplitude and the negative second companion vector in flux coordinates. -/
def Columns (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z b u h v g : X) : Prop :=
  ∀ C : X → X → X → X → X → Prop, C e e e o e →
    (∀ a u h v g b n x j y k, C a u h v g → ReadingEdge Q e o S K L a b n →
      NormStep Q e o z n u h x j → NormStep Q e o z n v g y k → C b x j y k) →
    C b u h v g

def Diagonal (Q : X → X → Prop) (u v g t : X) : Prop :=
  ∃ d, IntrinsicSum Q d g v ∧ IntrinsicSum Q t d u

def PathTrace (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (z b t : X) : Prop :=
  ∃ u h v g, Columns Q e o S K L z b u h v g ∧ Diagonal Q u v g t

theorem columns_step (path : Columns Q e o S K L z a u h v g)
    (edge : ReadingEdge Q e o S K L a b n)
    (one : NormStep Q e o z n u h x j) (two : NormStep Q e o z n v g y k) :
    Columns Q e o S K L z b x j y k :=
  fun C start step => step a u h v g b n x j y k (path C start step) edge one two

theorem norm_step_total (w : rw_marked Q e o f M D P) (rz : Aligned Q e z)
    (rn : Aligned Q e n) (u h : X) : ∃ x j, NormStep Q e o z n u h x j := by
  obtain ⟨a,zu,_⟩ := am_total w rz u
  obtain ⟨b,nu,_⟩ := am_total w rn u
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨j,hj⟩ := plus h a
  obtain ⟨x,bx⟩ := plus b j
  exact ⟨x,j,a,b,zu,hj,nu,bx⟩

theorem norm_step_axes (w : rw_marked Q e o f M D P)
    (ru : Aligned Q e u) (rh : Aligned Q e h) (step : NormStep Q e o z n u h x j) :
    Aligned Q e x ∧ Aligned Q e j := by
  obtain ⟨_,_,zu,hj,nu,bx⟩ := step
  have rj := an_sum_axis w rh (am_closed w zu ru) hj
  exact ⟨an_sum_axis w (am_closed w nu ru) rj bx,rj⟩

theorem diagonal_total (w : rw_marked Q e o f M D P) (u v g : X) :
    ∃ t, Diagonal Q u v g t := by
  obtain ⟨d,gd⟩ := (an_group w).reversible.onto g v
  obtain ⟨t,dt⟩ := (an_group w).reversible.onto d u
  exact ⟨t,d,an_swap w gd,an_swap w dt⟩

/-- Lift a packet along its own cells. The second column reads their same ratios. -/
theorem packet_columns (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : Packet Q e o S K L z e b y j) :
    ∃ U H V G, am_mul Q e o b y U ∧ am_mul Q e o b j H ∧ Columns Q e o S K L z b U H V G := by
  refine path (fun q u h => ∃ U H V G, am_mul Q e o q u U ∧ am_mul Q e o q h H ∧
    Columns Q e o S K L z q U H V G) ?_ ?_
  · exact ⟨e,e,o,e,am_one_left,am_one_left,fun _ start _ => start⟩
  rintro q u h b v k ⟨U,H,V,G,qu,qh,prev⟩ step
  obtain ⟨t,r,_,_,_,edge,_⟩ := id step
  obtain ⟨p,hp,pq,pt,pr⟩ := cell_multipliers w pin hi eq k' l' edge
  obtain ⟨m,pn,_⟩ := gaussian_norm w hi hp.1
  obtain ⟨_,tb,_⟩ := am_total w (am_star_axis w (am_star_rev w pt)) b
  obtain ⟨_,_,_,_,_,_,qx,_⟩ := id edge.2.2
  have nq := fun h => am_one_live w ((am_zero w qx).mpr (.inl h))
  have mr := (prime_returns w hi hp ((eq q).mp edge.1) nq pq pt pr pn tb).2.2.1
  obtain ⟨A,B,bv,bk,one⟩ := packet_normalize w pin hi eq k' l' hp pn pq qu qh step
  obtain ⟨_,_,zu,_⟩ := id one
  obtain ⟨C,F,two⟩ := norm_step_total w (ad_axis w zu) (ad_axis w mr) V G
  exact ⟨A,B,C,F,bv,bk,columns_step prev ⟨t,r,edge,mr⟩ one two⟩

/-- The determinant on any common path is the norm of the endpoint. -/
theorem columns_area (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (path : Columns Q e o S K L z b u h v g) :
    Gaussian Q e o i b ∧ (¬ SameRow Q b o) ∧
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    ∃ d, NormAt Q e o b d ∧ Area Q e o u h v g d := by
  refine path (fun b u h v g => Gaussian Q e o i b ∧ (¬ SameRow Q b o) ∧
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    ∃ d, NormAt Q e o b d ∧ Area Q e o u h v g d) ?_ ?_
  · exact ⟨(unit_one w hi).1,am_one_live w,am_unit,am_unit,am_null w,am_unit,e,
      ⟨e,am_star_one,am_one_left⟩,e,o,am_one_left,am_zero_left,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1⟩
  rintro a u h v g b n x j y k ⟨ha,na,ru,rh,rv,rg,d,ad,area⟩ edge one two
  obtain ⟨p,hp,pa,pn⟩ := prime_of_edge w pin hi eq k' l' edge
  have hb := gaussian_mul w hi hp.1 ha pa
  obtain ⟨c,bc,_⟩ := gaussian_norm w hi hb
  obtain ⟨rx,rj⟩ := norm_step_axes w ru rh one
  obtain ⟨ry,rk⟩ := norm_step_axes w rv rg two
  exact ⟨hb,fun h => ((am_zero w pa).mp h).elim hp.2.1 na,rx,rj,ry,rk,c,bc,
    area_step w ru rh rv rg one two area (norm_mul w pn ad pa bc)⟩

#print axioms columns_step
#print axioms norm_step_total
#print axioms norm_step_axes
#print axioms diagonal_total
#print axioms packet_columns
#print axioms columns_area
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
