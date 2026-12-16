import thermal.ReturnLimit
import thermal.ThermalUnit
/-! A conditional test of an energy accounting convention. The charge
is for just one new comparison at each step and assumes no recycling. -/

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

variable {N E τ κ ℓ : X} {n : Nat}

/-- Cumulative bill for one new returned relationship per step.
    Every increment must exhibit the relationship it charges for. -/
def Bill (K : X → X → X → Prop) (e f u : X) : Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (Origin (Links K))
    (fun j prev z => ∃ a x y, prev a ∧ Plus (Links K) e f a u z ∧
      Stage K j x ∧ ¬ Stage K j y ∧ Seen (Common.Shared K e) (Stage K (j+1)) x x y)

theorem charge (law : Repeat.Law K e f o) (bill : Bill K e f u n a)
    (inc : Plus (Links K) e f a u b) : Bill K e f u (n+1) b := by
  obtain ⟨_,_,x,y,sx,fresh,_,new⟩ := exact_return law n
  exact ⟨a,x,y,bill,inc,sx,fresh,new⟩

theorem bill_unique (law : Repeat.Law K e f o)
    (l : Bill K e f u n a) (r : Bill K e f u n b) : a=b := by
  have q := Binary.reflect (Q:=Links K) (fun _ _ => Iff.rfl) law
  have p := q.1.geometry.spine
  induction n generalizing a b with
  | zero => exact (p.pin l).trans (p.pin r).symm
  | succ n ih =>
    obtain ⟨_,_,_,la,sa,_⟩ := l
    obtain ⟨_,_,_,lb,sb,_⟩ := r
    obtain rfl := ih la lb
    exact p.incidence.single p.moves sa sb

/-- Every marked capacity is reached. The witness for the time works
    for every charge and hence does not depend on the chosen scale. -/
theorem metered (law : Repeat.Law K e f o) (count : Mark (Links K) e N) :
    ∃ n, ∀ u E, Times (Links K) e f N u E → Bill K e f u n E := by
  have q := Binary.reflect (Q:=Links K) (fun _ _ => Iff.rfl) law
  have p := q.1.geometry.spine
  refine count.induction
    (fun m => ∃ n, ∀ u E, Times (Links K) e f m u E → Bill K e f u n E) ?_ ?_
  · intro m hm
    obtain rfl := p.pin hm
    refine ⟨0,?_⟩
    intro u E load
    exact (p.incidence.rays.single (p.times_zero_left (product_axes load).2) load) ▸
      (show Bill K e f u 0 _ from p.origin)
  rintro a b ma ⟨n,ih⟩ step
  refine ⟨n+1,?_⟩
  intro u E load
  have ru := (product_axes load).2
  obtain ⟨t,at'⟩ := p.product ma.radial ru
  exact charge law (ih u t at') (p.right_dist
    ((p.incidence.projective_plus p.moves _ _ _).mp step) at' (p.unit_left ru) load)

/-- With a positive energy-length product, the cell charge is positive.
    For a finite marked capacity, this simple accounting model exhausts
    the entire load and the next distinct relation exceeds it. -/
theorem exhausts (law : Repeat.Law K e f o) (count : Mark (Links K) e N)
    (sk : SquareValue (Links K) e f κ) (nk : ¬ Origin (Links K) κ)
    (cell : Thermal.Cell (Links K) e f τ κ ℓ u) (load : Times (Links K) e f N u E) :
    ∃ n z, Bill K e f u n E ∧ Bill K e f u (n+1) z ∧ NormLess (Links K) e E z ∧
      ∀ w, Bill K e f u (n+1) w → ¬ NormBelow (Links K) e f w E := by
  have q := Binary.reflect (Q:=Links K) (fun _ _ => Iff.rfl) law
  have p := q.1.geometry.spine
  have anc := q.1.geometry.anchor
  have ab : Abelian (Links K) e f := (Binary.select _ q).2.2.1
  obtain ⟨_,_,_,_,_,act⟩ := cell.2
  obtain ⟨nu,nl⟩ := Thermal.factors p act nk
  have su := square_remove p (unit_central ab) cell.1 nl (ab act) sk
  obtain ⟨n,pay⟩ := metered law count
  obtain ⟨z,inc⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axis load) (product_axes load).2
  have le : NormBelow (Links K) e f E z := ⟨_,su,inc⟩
  have ne := (norm_strict p inc).mpr nu
  have next := charge law (pay u E load) inc
  refine ⟨n,z,pay u E load,next,⟨(norm_test p anc _ _).mpr le,ne⟩,?_⟩
  intro w hw small
  obtain rfl := bill_unique law next hw
  exact ne (norm_antisymm p le small)

#print axioms Bill
#print axioms charge
#print axioms bill_unique
#print axioms metered
#print axioms exhausts
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Growth
