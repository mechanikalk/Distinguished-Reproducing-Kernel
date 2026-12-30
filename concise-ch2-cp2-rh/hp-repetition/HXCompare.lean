import HXMass

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {α : Type} {I : α → Prop} {ι : α}
variable {F : (α → X → Prop) → X → Prop}
variable {A B : X → X → (α → X) → (α → X) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {Φ Ρ : ((X → X → X) × α × α) → X}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {U V Y Z S T : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}
variable {a₁ b₁ a₂ b₂ : X}

/-- Test any realization on its own walk. The two equalities share
    exactly the same position, change, and first component. -/
theorem hx_compare (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (pow : rpow_at Q e o p a x)
    (xm : Associate Q e o i x m)
    (walk : HVWalk Q e o i z m u j v b a₁ b₁ a₂ b₂) (coeff : IntrinsicSum Q a₁ b₂ t)
    (hit : HWZero Q e o i I F ι A J H N z m v t s) :
    HXMass Q e o a v t s := by
  obtain ⟨_,_,_,_,yv,_,slope,first,ts,_⟩ := hit
  obtain ⟨real,ny,_,_,_,nt,_⟩ := slope
  have av := hx_power w hi hp pn (am_star_axis w real) pow xm walk coeff
  have nv := fun vo => ny (am_trans yv vo)
  obtain ⟨ps,_,_,_,_,_,sg,pg,_⟩ := first
  have ae := hx_inverse w av ts nv ps
  have na : ¬ SameRow Q a o := fun ao => am_one_live w ((am_zero w ae).mpr (.inl ao))
  refine ⟨av,nv,nt,ps,ae,?_,fun _ aa _ => hx_half w ae aa,⟨_,sg,pg⟩,fun _ => hx_residual w ae⟩
  exact fun _ => ⟨fun au => (am_cancel w na au ae).mpr am_refl,
    fun us => am_move w ae am_refl (am_rev us) am_refl⟩

theorem hx_mass (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n) (pow : rpow_at Q e o p a x)
    (xm : Associate Q e o i x m) (hit : HWRoot Q e o K L i m z v t s) :
    HXMass Q e o a v t s := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,seq,_,_,⟨_,_,_,_,_,_,_,path,_,coeff⟩,trial⟩ := hit
  exact hx_compare w hi hp pn pow xm (hv_diagonal seq path) coeff trial

/-- A measured trace zero supplies an actual graph and both comparisons.
    Conversely the same graph supplies the trace zero. -/
theorem hx_trace (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p) (pn : NormAt Q e o p n)
    (pow : rpow_at Q e o p a x) (xm : Associate Q e o i x m) (dd : am_mul Q e o d d z) :
    ProbeTrace Q e o K L i d m o ↔
      ∃ v t s, HWRoot Q e o K L i m z v t s ∧ HXMass Q e o a v t s := by
  have rz := am_closed w dd (ad_axis w dd)
  refine (hv_trace w hi k' l' dd).trans ⟨?_,?_⟩
  · rintro ⟨t,coeff⟩
    obtain ⟨v,s,hit⟩ := (hw_found w k' l' hi rz).mp coeff
    exact ⟨v,t,s,hit,hx_mass w hi hp pn pow xm hit⟩
  rintro ⟨v,t,s,hit,_⟩
  exact ⟨t,(hw_found w k' l' hi rz).mpr ⟨v,s,hit⟩⟩

#print axioms hx_compare
#print axioms hx_mass
#print axioms hx_trace
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
