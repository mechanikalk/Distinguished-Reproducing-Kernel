import ProbeOrder

/- On the first radial, a compact table lookup at a negative real probe
   sends a rational input to the cube of one minus the scaled input. -/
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

namespace Probes
open Flow


theorem draw_fraction (h : Three Q e f i) {n m : Nat} (pos : 0 < m)
    (num : Numeral Q e f n a) (den : Numeral Q e f m d) (prod : Times Q e f d x a) :
    PointEncoded Q e f i (Seed.Root.realCode n m) x := by
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl _ pos)
  | succ k =>
    obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨o,ho⟩ := r.origin
    exact encode_multiplied h (a:=a) (b:=o) num ho den
      (CodeDraw.times_zero h (term_axis h (t:=.imag) rfl) ho)
      (p.plus_zero (numeral_radial num) ho) prod

theorem fr_real (h : Three Q e f i) {c : Fr} (enc : PointEncoded Q e f i c.code x) :
    NativeIncidenceDiagram.FiniteReal Q e f x := by
  obtain ⟨_,den⟩ := CodeDraw.number h c.den
  exact (Seed.Root.fraction h c.pos den enc).1

theorem fr_mul (h : Three Q e f i) {c d : Fr}
    (ex : PointEncoded Q e f i c.code x) (ey : PointEncoded Q e f i d.code y)
    (prod : Times Q e f x y z) : PointEncoded Q e f i (c.mul d).code z := by
  obtain ⟨_,sc⟩ := CodeDraw.number h c.den
  obtain ⟨_,sd⟩ := CodeDraw.number h d.den
  obtain ⟨_,_,nc,cx⟩ := Seed.Root.fraction h c.pos sc ex
  obtain ⟨_,_,nd,dy⟩ := Seed.Root.fraction h d.pos sd ey
  obtain ⟨_,num,mul⟩ := PairReading.numeral_mul h nc nd
  obtain ⟨_,den,scale⟩ := PairReading.numeral_mul h sc sd
  exact draw_fraction h (Nat.mul_pos c.pos d.pos) num den (h.clear_product cx dy prod scale mul)

theorem fr_complement (h : Three Q e f i) {c : Fr}
    (le : c.le one) (ex : PointEncoded Q e f i c.code x) (sum : Plus Q e f x y e) :
    PointEncoded Q e f i (one.sub c).code y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have bound := (Fr.unit _).mp le
  change PointEncoded Q e f i (Seed.Root.realCode (1*c.den - c.num*1) (1*c.den)) y
  rw [Nat.one_mul,Nat.mul_one]
  obtain ⟨_,den⟩ := CodeDraw.number h c.den
  obtain ⟨_,_,num,dx⟩ := Seed.Root.fraction h c.pos den ex
  obtain ⟨_,sub⟩ := CodeDraw.number h (c.den - c.num)
  obtain ⟨_,tot,add⟩ := PairReading.numeral_add h num sub
  have eq := (Axis.numeral_iff (Axis.from_pressure (pressure_iff.mpr h)) tot den).mpr
    ((Nat.add_comm _ _).trans (cut_cancel bound))
  obtain ⟨_,dy⟩ := p.product_exists r s (numeral_radial den) (((p.vertical ho).mpr sum).axes.2.1)
  have cleared := p.left_dist r s h.no_box sum dx dy (p.times_one r (numeral_radial den))
  exact draw_fraction h c.pos sub den (p.cancel ho cleared (eq ▸ add) ▸ dy)

theorem fr_cube (h : Three Q e f i) {c : Fr}
    (ex : PointEncoded Q e f i c.code x) (cube : Seed.Cube Q e x z) :
    PointEncoded Q e f i c.cube.code z := by
  obtain ⟨_,sq,mul⟩ := cube
  have p := panel_of_three h
  exact fr_mul h (fr_mul h ex ex ((p.times_iff _ _ _).mp sq)) ex ((p.times_iff _ _ _).mp mul)

/- A negative rational probe is selected once, independently of all inputs. -/
def NegativeProbe (Q : X → X → Prop) (e f i : X) (c : Fr) (g : X) :=
  ∃ a, PointEncoded Q e f i c.code a ∧ Opposite Q e f a g

theorem negative_probe (h : Three Q e f i) (c : Fr) : ∃ g, NegativeProbe Q e f i c g := by
  obtain ⟨_,p,r,_,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  obtain ⟨a,ha⟩ := encode h c.code
  obtain ⟨g,neg⟩ := p.solve ho (h.real_axis (fr_real h ha)) (zero_axis ho)
  exact ⟨g,a,ha,o,ho,neg⟩

theorem draw_step (h : Three Q e f i) {b : Nat} {u : Fr}
    (probe : NegativeProbe Q e f i (coef b) g) (hu : u.le one)
    (ex : PointEncoded Q e f i u.code x) (table : Seed.Dual Q e true x g z) :
    PointEncoded Q e f i (step b u).code z := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨a,ea,opp⟩ := probe
  have ra := fr_real h ea
  have rx := h.real_axis (fr_real h ex)
  have cg := h.real_conj (h.real_neg ra opp)
  obtain ⟨o,ho,ag⟩ := opp
  obtain ⟨m,xg⟩ := p.product_exists r s rx cg.1
  obtain ⟨n,xa⟩ := p.product_exists r s rx (h.real_axis ra)
  have en := fr_mul h ea ex (h.drawing_comm xa)
  have neg := p.left_dist r s h.no_box ag xa xg (CodeDraw.times_zero h rx ho)
  obtain ⟨_,co⟩ := p.conjugate_exists r (zero_axis ho)
  have pair : Pairing Q e f x g m :=
    ⟨_,_,_,_,_,_,_,_,p.on_axis rx ho,p.on_axis cg.1 ho,cg,co,xg,
      CodeDraw.zero_times h ho co.2.1,p.plus_zero (product_axis xg) ho⟩
  obtain ⟨y,form,cube⟩ := table
  obtain ⟨_,w,add⟩ := ((panel_of_three h).form_iff true x g y).mp form
  obtain rfl := p.pairing_unique r s w pair
  have sum := p.regroup r s h.no_box neg (p.commute ho add)
    (p.commute ho (p.plus_zero (.inl rfl) ho))
  exact fr_cube h (fr_complement h (coef_bound b hu) en sum) cube

theorem three_probes (h : Three Q e f i) :
    ∃ g : Nat → X, ∀ b, NegativeProbe Q e f i (coef b) (g b) := by
  obtain ⟨a,ha⟩ := negative_probe h (coef 0)
  obtain ⟨b,hb⟩ := negative_probe h (coef 1)
  obtain ⟨c,hc⟩ := negative_probe h (coef 2)
  refine ⟨fun n => if n=0 then a else if n=1 then b else c,?_⟩
  intro n
  cases n with
  | zero => exact ha
  | succ k =>
    cases k with
    | zero => exact hb
    | succ _ => exact hc

theorem probe_points (h : Three Q e f i) {F : X → X → X}
    (valid : ∀ x y, Seed.Dual Q e true x y (F x y)) :
    ∃ g : Nat → X, ∀ (b : Nat) {u : Fr} {x : X}, u.le one → PointEncoded Q e f i u.code x →
      PointEncoded Q e f i (step b u).code (F x (g b)) := by
  obtain ⟨g,hg⟩ := three_probes h
  exact ⟨g,fun b _ _ hu ex => draw_step h (hg b) hu ex (valid _ _)⟩

#print axioms draw_fraction
#print axioms fr_real
#print axioms fr_mul
#print axioms fr_complement
#print axioms fr_cube
#print axioms NegativeProbe
#print axioms negative_probe
#print axioms draw_step
#print axioms three_probes
#print axioms probe_points
end Probes
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
