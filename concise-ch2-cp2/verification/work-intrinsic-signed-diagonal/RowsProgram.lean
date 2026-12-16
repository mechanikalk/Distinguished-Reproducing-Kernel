import RowsArithmetic

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

theorem rows_cut_positive (p : Spine Q e f o) (x y z : X) :
    let I := Intercept Q e f o
    let C := fun a z => ∃ j s, I e a o e j ∧ I a j o e s ∧ I s j o e z
    Dual Q e true x y z ↔ ∃ a n u, I x y o e a ∧ I o e a e n ∧ I e e n e u ∧ C u z := by
  intro I C
  have re : Radial Q e e := .inl rfl
  have plus := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨u,⟨a,xy,step⟩,cube⟩
    have s := (plus e a u).mp step
    obtain ⟨n,an,nu⟩ := (rows_cut_arithmetic p re xy.1).1.mp s
    exact ⟨a,n,u,(rows_cut_pair p).mpr xy,an,nu,(rows_cut_cube p s.1).mp cube⟩
  rintro ⟨a,n,u,pair,an,nu,cube⟩
  have xy := (rows_cut_pair p).mp pair
  have s := (rows_cut_arithmetic p re xy.1).1.mpr ⟨n,an,nu⟩
  exact ⟨u,⟨a,xy,(plus _ _ _).mpr s⟩,(rows_cut_cube p s.1).mpr cube⟩

theorem rows_cut_negative (p : Spine Q e f o) (x y z : X) :
    let I := Intercept Q e f o
    let C := fun a z => ∃ j s, I e a o e j ∧ I a j o e s ∧ I s j o e z
    Dual Q e false x y z ↔ ∃ a u d j,
      I x y o e a ∧ I e e a e u ∧ C u d ∧ I e d o e j ∧ I e e o j z := by
  intro I C
  have re : Radial Q e e := .inl rfl
  have plus := p.incidence.projective_plus p.moves
  constructor
  · rintro ⟨u,⟨a,xy,step⟩,d,cube,inv⟩
    have s := (plus a u e).mp step
    have ru := ((plus _ _ _).mpr s).2.1
    have prog := (rows_cut_cube p ru).mp cube
    obtain ⟨_,_,_,_,last⟩ := id prog
    obtain ⟨j,star,out⟩ := (rows_cut_inverse p (rows_cut_axis p last)).mp inv
    exact ⟨a,u,d,j,(rows_cut_pair p).mpr xy,(rows_cut_sub p re).mpr s,prog,star,out⟩
  rintro ⟨a,u,d,j,pair,hit,prog,star,out⟩
  have s := (rows_cut_sub p re).mp hit
  have cube := (rows_cut_cube p (rows_cut_axis p hit)).mpr prog
  obtain ⟨_,_,_,_,last⟩ := prog
  exact ⟨u,⟨a,(rows_cut_pair p).mp pair,(plus _ _ _).mpr s⟩,d,cube,
    (rows_cut_inverse p (rows_cut_axis p last)).mpr ⟨_,star,out⟩⟩

/-- Recreate both signs from just the compact zero cells and the marks.
    Every operation on the right is the same incidence test. -/
theorem rows_cut_return (r : ReturnsAt K e f o) :
    let Q := fun x y => K x y o
    let I := Intercept Q e f o
    let C := fun a z => ∃ j s, I e a o e j ∧ I a j o e s ∧ I s j o e z
    (∀ x y t b, Radial Q e t → Radial Q e b →
      ∃ d, Radial Q e d ∧ I x y t b d ∧ ∀ c, I x y t b c → c=d) ∧
    ∀ x y z, (K x y z ↔ ∃ a n u, I x y o e a ∧ I o e a e n ∧ I e e n e u ∧ C u z) ∧
      (Dual (Links K) e false x y z ↔ ∃ a u d j,
        I x y o e a ∧ I e e a e u ∧ C u d ∧ I e d o e j ∧ I e e o j z) := by
  intro Q I C
  have eq : Equivalent (Links K) Q := fun _ _ => (RayCycle.compact_link r).symm
  have p := spine_under eq r.spine
  have ret := (Release.geometry r).2.2.2
  exact ⟨fun x y _ _ => rows_cut_total p x y,fun x y z =>
    ⟨(ret _ _ _).trans ((eq.dual e true x y z).trans (rows_cut_positive p x y z)),
    (eq.dual e false x y z).trans (rows_cut_negative p x y z)⟩⟩

#print axioms rows_cut_positive
#print axioms rows_cut_negative
#print axioms rows_cut_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Rows
