import BZReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f i n p q c x y U V : X}
variable {K L : X → X → X → Prop}
variable {S : X → X → Prop}

/-- At each live ordinate the tangent either returns to the starting
    abscissa or supplies a second point for a chord back to it. -/
def BRLoop (Q : X → X → Prop) (e o n c : X) : Prop :=
  ∀ x U, BJPoint Q e o c x U → ¬ SameRow Q U o →
    ∃ z Z, BJPoint Q e o c z Z ∧ BJThird Q e o n x U x U z ∧
      (SameRow Q x z ∨ BJThird Q e o n x U z Z x)

theorem br_loop (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (curve : BSDCubic Q e o K L i p n c) : BRLoop Q e o n c := by
  intro x U pt live
  obtain ⟨m,d,z,_,_,rz,first,hit,third,_⟩ :=
    (bp_double w kc lc hi hp pn two en curve pt.1 pt.2.1 pt.2.2).2.mpr live
  obtain ⟨Z,rZ,last,onZ⟩ := third.2.2.1
  obtain ⟨l,u,add,lz,mm⟩ := third.1
  have src : BGSource Q e o c x U z := ⟨pt,m,l,u,hit,add,lz,mm⟩
  refine ⟨z,Z,⟨rz,rZ,onZ⟩,bg_third src,?_⟩
  rcases hs_row_cases w x z with eq|ne
  · exact .inl eq
  obtain ⟨b,xz⟩ := (an_group w).reversible.toProbeSum.total x z
  exact .inr ⟨m,b,u,xz,bp_swap w add lz xz,mm,.inl ⟨ne,d,first,last⟩⟩

/-- Closure under the lines carries a point with live ordinate to
    every rational point above the same abscissa row. -/
theorem br_vertical (w : rw_marked Q e o f M D P) (loop : BRLoop Q e o n c)
    (pt : BJPoint Q e o c x U) (live : ¬ SameRow Q U o)
    (other : BJPoint Q e o c y V) (same : SameRow Q x y)
    (closed : BHClosed Q e o n c S) (start : S x U) : S y V := by
  obtain ⟨z,Z,out,tan,back⟩ := loop x U pt live
  rcases back with eq|line
  · exact closed x U x U y V pt pt other
      (bg_replace w tan (am_trans (am_rev eq) same)) start start
  have sz := closed x U x U z Z pt pt out tan start start
  exact closed x U z Z y V pt out other (bg_replace w line same) start sz

#print axioms BRLoop
#print axioms br_loop
#print axioms br_vertical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
