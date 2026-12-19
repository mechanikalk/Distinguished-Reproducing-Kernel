import HKTwin

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}

/-- For a fixed trial, stationarity of the assembled form is the
    original whole-graph column test, including literal origin output. -/
theorem hk_stationary (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F) (dd : am_mul Q e o d d z)
    (mem : R φ ρ) (live : ∃ j, I j ∧ ¬ SameRow Q (φ j) o)
    (rep : HKClosed Q e o K L d F R φ ρ C) :
    StationaryForm Q o C ↔ HPMode Q e o K L d I F R φ ρ := by
  let terms := fun (ψ σ : α → X) j => GraphPair Q e o K L d (ρ j) (φ j) (σ j) (ψ j)
  have rz := am_closed w dd (ad_axis w dd)
  constructor
  · intro closed
    refine ⟨mem,live,?_⟩
    intro ψ σ test
    obtain ⟨t,val⟩ := index_total (u':=terms ψ σ) w idx (by
      intro j _
      obtain ⟨a,rs,_⟩ := ap_total w (ρ j) (σ j)
      obtain ⟨b,xy,_⟩ := ap_total w (φ j) (ψ j)
      obtain ⟨c,zb,_⟩ := am_total w rz b
      obtain ⟨u,ac⟩ := (an_group w).reversible.toProbeSum.total a c
      exact ⟨u,(graph_pair_iff w k' l' dd rs xy zb).mpr ac⟩)
    exact ht_origin w idx val (closed t ((rep t).mpr ⟨ψ,σ,test,val⟩))
  intro mode t val
  obtain ⟨ψ,σ,test,sum⟩ := (rep t).mp val
  refine index_single (u':=terms ψ σ) w idx ?_ sum (mode.2.2 ψ σ test)
  intro j a b _ one two
  obtain ⟨r,rs,_⟩ := ap_total w (ρ j) (σ j)
  obtain ⟨m,xy,_⟩ := ap_total w (φ j) (ψ j)
  obtain ⟨n,zm,_⟩ := am_total w rz m
  exact (an_group w).single ((graph_pair_iff w k' l' dd rs xy zm).mp one)
    ((graph_pair_iff w k' l' dd rs xy zm).mp two)

theorem hk_mode (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (idx : IndexSum Q o I F) (mid : I ι) (dd : am_mul Q e o d d z)
    (fit : HKMatch Q e o K L d I F ι R T) :
    JoinedMode Q e o T ↔ ∃ φ ρ, HKAxis Q e I φ ∧ ¬ SameRow Q (φ ι) o ∧
      HPMode Q e o K L d I F R φ ρ := by
  constructor
  · rintro ⟨x,y,C,E,ax,_,nx,yo,one,two,closed⟩
    obtain ⟨φ,ρ,mem,axis,atx,rep⟩ := fit.2 _ _ _ _ ax yo one two
    have live := fun h => nx (am_trans (am_rev atx) h)
    exact ⟨φ,ρ,axis,live,(hk_stationary w k' l' idx dd mem ⟨ι,mid,live⟩ rep).mp closed⟩
  rintro ⟨φ,ρ,axis,live,mode⟩
  obtain ⟨x,C,E,atx,ax,one,two,rep⟩ := fit.1 _ _ mode.1 axis
  exact ⟨x,o,C,E,ax,am_null w,fun h => live (am_trans atx h),am_refl,one,two,
    (hk_stationary w k' l' idx dd mode.1 mode.2.1 rep).mpr mode⟩

#print axioms hk_stationary
#print axioms hk_mode
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
