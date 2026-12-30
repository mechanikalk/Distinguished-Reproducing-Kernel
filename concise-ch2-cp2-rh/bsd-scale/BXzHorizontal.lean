import BXzProbe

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- On the horizontal axis the two terms left after cancelling
    the constant can be read at the same argument. -/
theorem bxz_horizontal (w : rw_marked Q e o f M D P)
    (hA : Aligned Q e A) (ha : Aligned Q e a) (hb : Aligned Q e b)
    (dB : am_mul Q e o d B J) (cube : hs_cube Q e o a l)
    (Ea : am_mul Q e o E a i) (dA : am_mul Q e o d A j)
    (power : hs_cube Q e o x k)
    (lk : am_mul Q e o l k u) (dk : am_mul Q e o d k v)
    (ix : am_mul Q e o i x s) (jx : am_mul Q e o j x t)
    (test : BXzTest Q e o A B E J a b d x o) :
    ∃ m, IntrinsicSum Q u s m ∧ IntrinsicSum Q v t m := by
  have grp := an_group w
  have add := grp.reversible.toProbeSum.total
  have zero := grp.reversible.toProbeSum.zero (ra_origin w)
  have oo := am_zero_right w (show Aligned Q e o from cd_axis w (rc_null am_refl))
  obtain ⟨g,ax,_⟩ := am_total w ha x
  obtain ⟨q,Ax,_⟩ := am_total w hA x
  obtain ⟨n,kq⟩ := add k q
  obtain ⟨z,nB⟩ := add n B
  obtain ⟨m,dn,_⟩ := am_total w (ad_axis w dB) n
  obtain ⟨y,dz,_⟩ := am_total w (ad_axis w dB) z
  have left := test z g o y ax (am_zero_right w hb) dz
    ⟨k,q,n,z,o,power,Ax,kq,nB,oo,(zero z).1⟩
  obtain ⟨f',us⟩ := add u s
  obtain ⟨y',last⟩ := add f' J
  have right : BUError Q e o E J g o y' := ⟨u,s,f',y',o,hs_cube_product w cube power ax lk,
    bhc_assoc w Ea ax ix,us,last,oo,(zero y').1⟩
  have eq := bu_error_unique w right left am_refl am_refl
  have fm := grp.cancel (an_swap w last) (an_swap w (ag_distrib w nB dn dB dz)) eq
  exact ⟨m,(ag_rows w am_refl am_refl fm).mp us,ag_distrib w kq dk (bhc_assoc w dA Ax jx) dn⟩

#print axioms bxz_horizontal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
