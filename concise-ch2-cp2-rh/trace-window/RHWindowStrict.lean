import RHWindowOverlap

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}
variable {A B C E F G H I J N R T U V W Y Z : X}

variable {α β γ δ μ ν ξ η ρ σ : X}

/-- At a zero of any finite path, including a mixed word, the
    lower inequality is strict. This includes all names of zero. -/
theorem window_strict (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (scale : RadiusScale Q e o α β γ μ)
    (sa : IntrinsicSum Q s a e) (ad : IntrinsicSum Q a d s) (dn : NormAt Q e o d m)
    (cs : Casimir Q e o s c) (shift : IntrinsicSum Q c e z)
    (path : PathTrace Q e o S K L z q t) (null : SameRow Q t o) :
    Critical Q e o s ∧ ro_less Q e o γ m := by
  obtain ⟨rs,_,line⟩ := residual_trace w hi eq k' l' cs shift path null
  have exactPath : PathTrace Q e o S K L z q o := by
    obtain ⟨u,x,v,y,col,b,by',tb⟩ := path
    exact ⟨u,x,v,y,col,b,by',(ag_rows w null am_refl am_refl).mp tb⟩
  have near := gap_approach w hi eq k' l' rs (residual_approach w cs shift exactPath)
  obtain ⟨l,pl,gl⟩ := radius_limit w hi eq k' l' scale rs sa ad dn near
  refine ⟨line,l,⟨pl,?_⟩,gl⟩
  intro lo
  have mg := am_rev ((rc_add_zero w lo).mp gl)
  have zg := (ag_rows w am_refl mg am_refl).mp (window_shift w line sa ad dn cs shift)
  exact powers_exclude w hi eq k' l' scale zg path null

#print axioms window_strict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
