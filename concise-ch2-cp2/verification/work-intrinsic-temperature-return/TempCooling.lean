import TempFront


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

theorem add_exponents (p : Spine Q e f o) (left : Power Q e f d i a)
    (right : Power Q e f d j b) (mul : Times Q e f a b c) :
    Power Q e f d (i+j) c := by
  induction j generalizing b c with
  | zero =>
    obtain ⟨_,rfl⟩ := right
    obtain rfl := p.incidence.rays.single mul (p.unit_right (product_axes mul).1)
    exact left
  | succ j ih =>
    obtain ⟨t,prev,td⟩ := right
    obtain ⟨u,at'⟩ := p.product (product_axes mul).1 (product_axes td).1
    exact ⟨u,ih prev at',p.associate at' td mul⟩

theorem multiply_exponents (p : Spine Q e f o) (base : Power Q e f d i a)
    (pow : Power Q e f a j b) : Power Q e f d (i*j) b := by
  induction j generalizing b with
  | zero =>
    have rd : Radial Q e d := by
      cases i with
      | zero => exact base.1
      | succ _ =>
        obtain ⟨_,_,m⟩ := base
        exact (product_axes m).2
    exact ⟨rd,pow.2⟩
  | succ j ih =>
    obtain ⟨t,prev,mul⟩ := pow
    exact add_exponents p (ih prev) base mul

/-- If T=b/(2a) ≤ 1/(2n), then w*d^n ≤ 1. -/
theorem comparison (law : ReturnsAt K e f o) {n : Nat} (hb : 1 ≤ j) (le : n*j ≤ i)
    (resp : Response K e f x i j w) (row : K x x d) (pow : Power (Links K) e f d n c)
    (wc : Times (Links K) e f w c z) : NormBelow (Links K) e f z e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨sw,d',u,v,row',du,wv,bal⟩ := resp
  obtain rfl := datum_functional law.datum _ _ _ _ row' row
  obtain ⟨sd,ed,_⟩ := diagonal law row
  obtain ⟨sc,_⟩ := at_power law row pow
  obtain ⟨t,ct,rt,_⟩ := powers p (product_axes wc).2 j
  obtain ⟨h,dh,hu⟩ := rational_prefix p anc ab sd ed le du
  obtain ⟨_,_,_,only⟩ := powers p (norm_square_fixed p sd).1 (n*j)
  have eq := (only _ dh).trans (only _ (multiply_exponents p pow ct)).symm
  have tu := (show NormBelow (Links K) e f t u from eq ▸ hu)
  obtain ⟨s,tv⟩ := p.product rt (product_axes bal).2
  have se := norm_mul p (unit_central ab) (rational_nonnegative p ab sw wv)
    (ab tv) (ab bal) tu
  exact rational_reflect p anc ab (square_product p (unit_central ab) sw sc wc)
    hb (rational_product p ab wc ct wv tv) se

/-- All possible new diagonal outputs cool uniformly. For every marked
    tolerance the same threshold n works for every rational T ≤ 1/(2n)
    and every starting point. -/
theorem uniform_cold (law : ReturnsAt K e f o) (mk : Mark (Links K) e m) :
    ∃ n : Nat, ∀ i j : Nat, 1 ≤ j → n*j ≤ i → ∀ a x w, K a a x →
      Response K e f x i j w → ∃ z, Times (Links K) e f m w z ∧ NormLess (Links K) e z e := by
  obtain ⟨p,anc,ab,_⟩ := geometry law
  obtain ⟨n,est⟩ := escape p anc mk
  refine ⟨n,?_⟩
  intro i j hj le a x w out resp
  have sw := resp.1
  have nw := responsive law hj resp
  obtain ⟨d,_,row,_⟩ := Release.rises law x
  obtain ⟨b,pow,rb,_⟩ := powers p (norm_square_fixed p (diagonal law row).1).1 n
  obtain ⟨u,wb⟩ := p.product (norm_square_fixed p sw).1 rb
  have cap := comparison law hj le resp row pow wb
  apply small p anc ab _ sw nw wb cap
  refine est n (Nat.le.refl) (Power (Links K) e f d) (fun _ _ pr => (at_power law row pr).2) ?_ b pow
  rintro l y ⟨v,pr,vy⟩
  exact ⟨v,(gain law out row pr vy).imp fun _ t => ⟨pr,t⟩⟩

#print axioms add_exponents
#print axioms multiply_exponents
#print axioms comparison
#print axioms uniform_cold
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Temperature
