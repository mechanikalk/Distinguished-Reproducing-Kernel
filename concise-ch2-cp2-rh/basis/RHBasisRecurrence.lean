import RHBasisRows
import RHZonalFirst

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c a' b' c' d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W : X → X → Prop} {I J N : X → Prop}
variable {F G H : (X → X → Prop) → X → Prop}

/-- For R_n=(n+1)Q_n the law reads
    α R_n + γ R_(n−2) + δ X R_(n−1) = β R_(n−1).
    The consecutive indices l,m,n,r are n−2,n−1,n,n+1.
    The factor equations give α=r(n+m), γ=m(n+r), β=4n² and δ+2=2β.
    Initial coefficients and support are asserted in the same statement. -/
def BasisRecurrence (Q : X → X → Prop) (e o : X) :=
  ZonalFirst Q e o ∧
  (∀ n j x, rc_count Q e o n → BasisEntry Q e o n j x →
    (SameRow Q x o ↔ ¬ Within Q e o j n)) ∧
  ∀ l, rc_count Q e o l → ∃ m n r i v g h α β γ δ t z,
    IntrinsicSum Q l e m ∧ IntrinsicSum Q m e n ∧ IntrinsicSum Q n e r ∧
    IntrinsicSum Q n m i ∧ IntrinsicSum Q n r v ∧
    am_mul Q e o r i α ∧ am_mul Q e o m v γ ∧
    IntrinsicSum Q n n g ∧ am_mul Q e o n g h ∧ IntrinsicSum Q h h β ∧
    IntrinsicSum Q e e t ∧ IntrinsicSum Q β β z ∧ IntrinsicSum Q δ t z ∧
    rc_count Q e o α ∧ rc_count Q e o β ∧ rc_count Q e o γ ∧ rc_count Q e o δ ∧
    ∀ j, rc_count Q e o j →
    (∃ x y z c, BasisScaled Q e o n j x ∧ BasisScaled Q e o m j y ∧ BasisScaled Q e o l j z ∧
      ((j = o ∧ c = o) ∨ ∃ i, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧ BasisScaled Q e o m i c)) ∧
    ∀ x y z c, BasisScaled Q e o n j x → BasisScaled Q e o m j y →
      BasisScaled Q e o l j z →
      ((j = o ∧ c = o) ∨ ∃ i, rc_count Q e o i ∧ IntrinsicSum Q i e j ∧ BasisScaled Q e o m i c) →
      ∃ ρ σ τ ε θ, am_mul Q e o α x ρ ∧ am_mul Q e o β y σ ∧
        am_mul Q e o γ z τ ∧ am_mul Q e o δ c ε ∧
        IntrinsicSum Q ρ τ θ ∧ IntrinsicSum Q θ ε σ

theorem basis_recurrence (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    BasisRecurrence Q e o := by
  refine ⟨zonal_first w,?_,?_⟩
  · rintro n j x hn ⟨_,label,path⟩
    exact zcoeff_cut w pin hn label path
  intro l hl
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨m,lm⟩ := add l e
  obtain ⟨n,mn⟩ := add m e
  obtain ⟨r,nr⟩ := add n e
  obtain ⟨i,v,g,h,α,β,γ,δ,t,z,ni,nv,ri,mv,ng,nh,hh,ee,bb,dt,ha,hb,hc,hd,bal⟩ :=
    basis_factors w (rc_succ hl lm) mn nr
  exact ⟨m,n,r,i,v,g,h,α,β,γ,δ,t,z,lm,mn,nr,ni,nv,ri,mv,ng,nh,hh,ee,bb,dt,ha,hb,hc,hd,
    basis_rows w pin hl lm mn nr bal ha hb hc hd⟩

#print axioms BasisRecurrence
#print axioms basis_recurrence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
