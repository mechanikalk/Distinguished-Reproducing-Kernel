import ThermalCensusReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f m n : X}

/-- A bounded range of count tags cannot separate all projection
    readings on any positive shell. A reading may have several tags.
    Neither monotonicity nor a choice of representatives is needed. -/
theorem thermal_projection_tags (w : rw_marked Q e o f M D P)
    (cn : rc_count Q e o n) (pm : ro_positive Q e o m) (R : X → X → Prop)
    (all : ∀ a, ShellProjection Q e o m a →
      ∃ k, rc_count Q e o k ∧ ro_less Q e o k n ∧ R a k)
    (sep : ∀ a b i j, ShellProjection Q e o m a → ShellProjection Q e o m b →
      R a i → R b j → SameRow Q i j → SameRow Q a b) : False := by
  refine rc_induct cn (fun N => ∀ r, ro_positive Q e o r → ∀ T : X → X → Prop,
    (∀ a, ShellProjection Q e o r a →
      ∃ k, rc_count Q e o k ∧ ro_less Q e o k N ∧ T a k) →
    (∀ a b i j, ShellProjection Q e o r a → ShellProjection Q e o r b →
      T a i → T b j → SameRow Q i j → SameRow Q a b) → False) ?_ ?_ m pm R all sep
  · intro N no r pr T cover _
    obtain ⟨i,ci,lt,_⟩ := cover r
      ((thermal_projection_iff w).mpr ⟨pr.1,thermal_le_same w am_refl⟩)
    obtain ⟨t,pt,it⟩ := ro_lt_rows w lt am_refl no
    exact pt.2 (ro_proper w (roc_nonnegative w ci) pt.1 it).2
  intro l N cl ih le r pr T cover separate
  -- The endpoint tag k is unavailable throughout the lower half.
  have top : ShellProjection Q e o r r :=
    (thermal_projection_iff w).mpr ⟨pr.1,thermal_le_same w am_refl⟩
  obtain ⟨k,ck,kn,rk⟩ := cover r top
  obtain ⟨d,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨p,pp,dp,_⟩ := thermal_divide w (ro_rise w (ro_unit w).1 (ro_unit w) two) pr
  have cut : ro_less Q e o p r := ⟨p,pp,(ri_double w two).mp dp⟩
  have lift : ∀ a, ShellProjection Q e o p a → ShellProjection Q e o r a := by
    intro a pa
    obtain ⟨na,ap⟩ := (thermal_projection_iff w).mp pa
    exact (thermal_projection_iff w).mpr ⟨na,thermal_le_trans w ap (thermal_weak cut)⟩
  have free : ∀ a i, ShellProjection Q e o p a → T a i → ¬ SameRow Q i k := by
    intro a i pa ai ik
    have ar := thermal_le_lt w ((thermal_projection_iff w).mp pa).2 cut
    exact ro_strict w ar (separate a r i k (lift a pa) top ai rk ik)
  have split : ∀ i, rc_count Q e o i → ro_less Q e o i N →
      SameRow Q i l ∨ ro_less Q e o i l := by
    intro i ci lt
    obtain ⟨v,cv,iv⟩ := (thermal_projection_count w cl ci (an_swap w le)).2.mp lt
    rcases ro_cases w v with vo|nv
    · exact .inl ((rc_add_zero w vo).mp iv)
    exact .inr ((roc_gap w ci cl).mpr ⟨v,cv,nv,iv⟩)
  -- Keep all tags below l. Replace a tag agreeing with l by k.
  let U := fun a i => (T a i ∧ ro_less Q e o i l) ∨
    (SameRow Q i k ∧ ∃ j, T a j ∧ SameRow Q j l)
  refine ih p pp U ?_ ?_
  · intro a pa
    obtain ⟨i,ci,lt,ai⟩ := cover a (lift a pa)
    rcases split i ci lt with il|low
    · have kl := (split k ck kn).resolve_left (fun eq => free a i pa ai (am_trans il (am_rev eq)))
      exact ⟨k,ck,kl,.inr ⟨am_refl,i,ai,il⟩⟩
    exact ⟨i,ci,low,.inl ⟨ai,low⟩⟩
  intro a b i j pa pb ai bj ij
  rcases ai with ⟨old,_⟩|⟨ik,u,au,ul⟩
  · rcases bj with ⟨other,_⟩|⟨jk,_⟩
    · exact separate a b i j (lift a pa) (lift b pb) old other ij
    exact False.elim (free a i pa old (am_trans ij jk))
  rcases bj with ⟨other,_⟩|⟨_,v,bv,vl⟩
  · exact False.elim (free b j pb other (am_trans (am_rev ij) ik))
  exact separate a b u v (lift a pa) (lift b pb) au bv (am_trans ul (am_rev vl))

#print axioms thermal_projection_tags
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
