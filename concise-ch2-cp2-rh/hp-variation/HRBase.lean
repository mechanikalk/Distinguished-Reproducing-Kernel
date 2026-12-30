import HRSide

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d h j x y z : X} {K L : X → X → X → Prop}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop} {φ ρ : α → X}

theorem hr_zero_pair (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (ψ : α → X) : HRPair Q e o F (fun _ => o) ψ o := by
  refine idx (fun _ G => HRPair Q e o G (fun _ => o) ψ o) rfl ?_
  intro _ _ i prev _
  exact ⟨o,o,prev,ap_zero w (ψ i),((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩

/-- Supply the mixed reading for each graph test and split it into
    the two original pairings. The blank source adds zero. -/
theorem hr_base (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (idx : IndexSum Q o I F)
    (trial : HQTrial Q e o K L d I F A x h y j) :
    ∃ φ ρ, HRSide Q e o I F A z (fun _ => o) x h y j φ ρ := by
  obtain ⟨rx,rh,ry,rj,φ,ρ,mem,axis,read⟩ := trial
  refine ⟨φ,ρ,rx,rh,ry,rj,mem,axis,?_⟩
  intro ξ η ψ σ test
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨t,terms⟩ := index_total
    (u':=fun i => GraphPair Q e o K L d (ρ i) (φ i) (σ i) (ψ i)) w idx (by
      intro i _
      obtain ⟨a,rs,_⟩ := ap_total w (ρ i) (σ i)
      obtain ⟨m,xy,_⟩ := ap_total w (φ i) (ψ i)
      obtain ⟨b,zm,_⟩ := am_total w rz m
      obtain ⟨s,ab⟩ := (an_group w).reversible.toProbeSum.total a b
      exact ⟨s,(graph_pair_iff w k' l' dd rs xy zm).mpr ab⟩)
  obtain ⟨l,r,hl,jr,lr⟩ := read ξ η t ⟨ψ,σ,test,terms⟩
  obtain ⟨a,m,b,rs,xy,zm,ab⟩ := hp_mixed (ρ:=ρ) (φ:=φ) (σ:=σ) (ψ:=ψ)
    w k' l' dd idx terms
  exact ⟨t,l,r,⟨a,m,b,o,t,rs,xy,zm,hr_zero_pair w idx ψ,ab,
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2⟩,hl,jr,lr⟩

/-- Every mixed reading agrees with the value supplied by a blank-source
    test, even if its individual summands have different names. -/
theorem hr_trial (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (idx : IndexSum Q o I F)
    (side : HRSide Q e o I F A z (fun _ => o) x h y j φ ρ) :
    HQTrial Q e o K L d I F A x h y j := by
  obtain ⟨rx,rh,ry,rj,mem,axis,read⟩ := side
  refine ⟨rx,rh,ry,rj,φ,ρ,mem,axis,?_⟩
  rintro ξ η t ⟨ψ,σ,test,terms⟩
  obtain ⟨s,l,r,⟨a,m,b,n,u,rs,xy,zm,src,ab,un⟩,hl,jr,lr⟩ := read ξ η ψ σ test
  obtain ⟨a',m',b',rs',xy',zm',ab'⟩ := hp_mixed (ρ:=ρ) (φ:=φ) (σ:=σ) (ψ:=ψ)
    w k' l' dd idx terms
  have same : ∀ U V : α → X, ∀ {p q}, HRPair Q e o F U V p → HRPair Q e o F U V q →
      SameRow Q p q := by
    intro U V p q one two
    exact index_single (u':=fun i => ap_value Q e o (U i) (V i)) w idx
      (fun _ _ _ _ left right => ap_unique w left right) one two
  have us := (rc_add_zero w (same (fun _ => o) ψ src (hr_zero_pair w idx ψ))).mp un
  have bb := am_congr w zm zm' am_refl (same φ ψ xy xy')
  have ut := (an_group w).single ((ag_rows w (same ρ σ rs rs') bb am_refl).mp ab) ab'
  exact ⟨l,r,hl,jr,(ag_rows w am_refl (am_trans (am_rev us) ut) am_refl).mp lr⟩

#print axioms hr_zero_pair
#print axioms hr_base
#print axioms hr_trial
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
