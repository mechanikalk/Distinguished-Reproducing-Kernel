import TempEscape


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth Release

open NativeIncidencePlane (Power)
variable {i j : Nat} {h k l : X}

/-- The possible outputs after n+1 diagonal evaluations. Each point
    has an actual predecessor. No choice of an infinite orbit is made. -/
def Front (K : X → X → X → Prop) : Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun x => ∃ a, K a a x)
    (fun _ A y => ∃ x, A x ∧ K x x y)

theorem predecessor (hx : Front K i x) : ∃ a, K a a x := by
  cases i with
  | zero => exact hx
  | succ _ =>
    obtain ⟨a,_,k⟩ := hx
    exact ⟨a,k⟩

theorem front (law : ReturnsAt K e f o) {A : Nat → X → Prop} (start : ∃ x, A 0 x)
    (step : ∀ j x y, A j x → (∀ L, FullReply K L → L x x y) → A (j+1) y) (i : Nat) :
    ∃ y, A (i+1) y ∧ Front K i y := by
  have same (x y : X) (v : K x x y) (L) (l : FullReply K L) :=
    (MatchesAll.same (datum_full law.datum) l x x y).mp v
  induction i with
  | zero =>
    obtain ⟨x,hx⟩ := start
    obtain ⟨y,_,k,_⟩ := Release.rises law x
    exact ⟨y,step 0 x y hx (same _ _ k),x,k⟩
  | succ i ih =>
    obtain ⟨x,hx,fx⟩ := ih
    obtain ⟨y,_,k,_⟩ := Release.rises law x
    exact ⟨y,step _ x y hx (same _ _ k),x,fx,k⟩

theorem far (law : ReturnsAt K e f o) (mk : Mark (Links K) e m) :
    ∃ n : Nat, ∀ i, n ≤ i → ∀ x, Front K i x → NormLess (Links K) e m x := by
  obtain ⟨p,anc,_,_⟩ := geometry law
  obtain ⟨n,get⟩ := escape p anc mk
  refine ⟨n,fun i le => get i le (Front K) ?_ ?_⟩
  · intro j x hx
    obtain ⟨_,out⟩ := predecessor hx
    exact (diagonal law out).2.1
  rintro j y ⟨x,hx,row⟩
  obtain ⟨a,out⟩ := predecessor hx
  have rx := (norm_square_fixed p (diagonal law out).1).1
  obtain ⟨z,inc⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (b:=e) rx (.inl rfl)
  exact ⟨x,z,hx,inc,next_unit law out row inc⟩

/-- Rational temperatures T=b/(2a) have relative response w given by
    d^a w^b = 1. The powers are the already recovered incidence operations. -/
def Response (K : X → X → X → Prop) (e f x : X) (a b : Nat) (w : X) :=
  SquareValue (Links K) e f w ∧ ∃ d u v, K x x d ∧
    Power (Links K) e f d a u ∧ Power (Links K) e f w b v ∧ Times (Links K) e f u v e

theorem represented (law : ReturnsAt K e f o) :
    Response K e f x i 1 w ↔ Weight K e f x i w := by
  have p := (geometry law).1
  constructor
  · rintro ⟨_,d,u,v,k,pow,⟨_,⟨rw,rfl⟩,mul⟩,bal⟩
    obtain rfl := p.incidence.rays.single mul (p.unit_left rw)
    exact ⟨d,u,k,pow,bal⟩
  intro h
  have sw := (positive law h).1
  obtain ⟨d,u,k,pow,bal⟩ := h
  have rw := (product_axes bal).2
  exact ⟨sw,d,u,w,k,pow,⟨e,⟨rw,rfl⟩,p.unit_left rw⟩,bal⟩

theorem live_right (p : Spine Q e f o) (mul : Times Q e f x y z)
    (nz : ¬ Origin Q z) : ¬ Origin Q y := by
  intro eq
  obtain rfl := p.pin eq
  exact nz (p.incidence.rays.single (p.times_zero_right (product_axes mul).1) mul ▸ p.origin)

theorem responsive (law : ReturnsAt K e f o) (hb : 1 ≤ j)
    (resp : Response K e f x i j w) : ¬ Origin (Links K) w := by
  have p := (geometry law).1
  obtain ⟨_,_,_,_,_,_,pow,bal⟩ := resp
  cases j with
  | zero => cases hb
  | succ _ =>
    obtain ⟨_,_,mul⟩ := pow
    exact live_right p mul (live_right p bal p.unit)

/-- Uniform in the initial point, in the full reply used at each stage,
    and in every represented rational temperature up to and including
    the critical value. In particular no cooling schedule is required. -/
theorem fades (law : ReturnsAt K e f o) (mk : Mark (Links K) e m) :
    ∃ n : Nat, ∀ k, n ≤ k → ∀ x, Front K k x →
      ∀ a b : Nat, 1 ≤ b → b ≤ a → ∀ w, Response K e f x a b w →
        ∃ u, Times (Links K) e f m w u ∧ NormLess (Links K) e u e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨n,get⟩ := far law mk
  refine ⟨n,?_⟩
  intro k le x hx a b hb ba w h
  have nw := responsive law hb h
  obtain ⟨sw,d,u,v,row,hd,hw,bal⟩ := h
  have lt := get (k+1) (Nat.le.step le) d ⟨x,hx,row⟩
  obtain ⟨sd,ed,_⟩ := diagonal law row
  obtain ⟨z,wd⟩ := p.product (norm_square_fixed p sw).1 (norm_square_fixed p sd).1
  exact small p anc ab lt sw nw wd (rational_envelope p anc ab sd sw ed ba hb hd hw bal z wd)

#print axioms Front
#print axioms predecessor
#print axioms front
#print axioms far
#print axioms Response
#print axioms represented
#print axioms live_right
#print axioms responsive
#print axioms fades
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
