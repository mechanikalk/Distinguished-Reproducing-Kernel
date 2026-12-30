import BSDMinor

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


variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {ι : α} {A B : X → X → (α → X) → (α → X) → Prop}
variable {C : X → X → X → X → X → X → X → X → X → X → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}
variable {J : ((X → X → X) × α × α) → Prop}
variable {H : (((X → X → X) × α × α) → X → Prop) → X → Prop}
variable {N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))}

/-- The trace vanishes and its first coefficient is nonblank. No state
    or Gram observation appears in this test on the two columns. -/
def BSDOrderOne (Q : X → X → Prop) (o : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop) (z : X) : Prop :=
  ∃ t, HVAt Q C z z o t ∧ ¬ SameRow Q t o

/-- Fix the order, its graph and its midpoint test before either shift.
    The alternatives cover both zero and nonzero trace. -/
def BSDBalance (Q : X → X → Prop) (e o i q : X)
    (C : X → X → X → X → X → X → X → X → X → X → Prop)
    {α : Type} (I : α → Prop) (F : (α → X → Prop) → X → Prop) (ι : α)
    (A : X → X → (α → X) → (α → X) → Prop)
    (H : (((X → X → X) × α × α) → X → Prop) → X → Prop)
    (N : (X × (((X → X → X) × α × α) → X)) × (X × (((X → X → X) × α × α) → X))) : Prop :=
  ∀ h d z, Aligned Q e h → am_mul Q e o i h d → am_mul Q e o d d z →
    let R := HKJoin ι ι A A o o
    let state := HMEigen Q e o H R (HMCore Q e o H R N) h
    (BSDOrderOne Q o C z ↔ BSDRankOne Q e o H R N h) ∧
    ((∃ c t, HVAt Q C z z c t ∧ ¬ SameRow Q c o) ↔ ¬ ∃ U V, state U V) ∧
    ((∃ c t, HVAt Q C z z c t ∧ ¬ SameRow Q c o) ∨ BSDOrderOne Q o C z) ∧
    ∀ t, HVAt Q C z z o t → ¬ SameRow Q t o ∧
      ∃ x Φ Ρ m, HVReturnPair Q e o I F ι A z q o t x Φ Ρ ∧
        HRSlope Q e o I F ι A H z x Φ m t

theorem bsd_balance (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (seq : HVSequence Q e o i q C) (copy : HVCopy Q e o K L i q C W I F ι A B)
    (twin : HQTwin Q e o I F ι A J H N) :
    BSDBalance Q e o i q C I F ι A H N := by
  intro h d z rh ih dd R state
  have rz := am_closed w dd (ad_axis w dd)
  obtain ⟨_,realize,_,spectral⟩ := (hv_law w hi kc lc seq copy).2.2.2 J H N twin
  have eq := spectral h d z rh ih dd
  have live : ∀ t, HVAt Q C z z o t → ¬ SameRow Q t o :=
    fun _ v => (hv_live w hi kc lc rz (hv_at seq v)).2
  have exactOrder : BSDOrderOne Q o C z ↔ ∃ U V, state U V := by
    refine Iff.trans ?_ eq
    exact ⟨fun ⟨t,v,_⟩ => ⟨t,v⟩,fun ⟨t,v⟩ => ⟨t,v,live t v⟩⟩
  have cases' : (∃ c t, HVAt Q C z z c t ∧ ¬ SameRow Q c o) ∨ BSDOrderOne Q o C z := by
    obtain ⟨c,t,v⟩ := hv_values w seq rz rz
    rcases hs_row_cases w c o with co|nc
    · have root := (hv_unique (c':=o) (t':=t) w seq v).mpr ⟨am_rev co,am_refl⟩
      exact .inr ⟨t,root,live t root⟩
    exact .inl ⟨c,t,v,nc⟩
  refine ⟨exactOrder.trans (bsd_minor w twin.1 twin.2.2.2.1).symm,⟨?_,?_⟩,cases',
    fun t v => ⟨live t v,realize z rz t v⟩⟩
  · rintro ⟨c,t,v,nc⟩ ev
    obtain ⟨_,root⟩ := eq.mpr ev
    exact nc ((hv_unique w seq root).mp v).1
  intro absent
  exact cases'.resolve_right (fun simple => absent (exactOrder.mp simple))

#print axioms BSDOrderOne
#print axioms BSDBalance
#print axioms bsd_balance
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
