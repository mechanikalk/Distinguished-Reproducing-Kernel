import RHRivalWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


open Concise.ClaudeModel Concise.ClaudeModel.Fld

variable {F : Type} [Fld F] {W : X → X → F} {ρ : F}

/-- Any reading of the raw product and sum respects the column
    operation. No rank, marking or involution is used. -/
theorem rival_linear (prod : ∀ x y p z, ContactProduct Q x y p z → ∀ k, W z k = W x y * W p k)
    (sum : ∀ x y z, IntrinsicSum Q x y z → ∀ k, W z k = W x k + W y k)
    (ui : ContactColumn Q x y u i) (k : X) : W i k = testColumn W x y u k := by
  obtain ⟨a,b,c,ua,ab,bc,ci⟩ := ui
  rw [sum _ _ _ ci,prod _ _ _ _ bc,sum _ _ _ ab,prod _ _ _ _ ua]
  unfold testColumn
  fring

theorem rival_cross (prod : ∀ x y p z, ContactProduct Q x y p z → ∀ k, W z k = W x y * W p k)
    (sum : ∀ x y z, IntrinsicSum Q x y z → ∀ k, W z k = W x k + W y k)
    (pz : ContactMinor Q u v k l p z) (q : X) : W z q = testMinor W u v k l * W p q := by
  obtain ⟨r,s,t,b,pr,rs,pt,tb,bz⟩ := pz
  have eq := sum _ _ _ bz q
  rw [prod _ _ _ _ rs,prod _ _ _ _ pr,prod _ _ _ _ tb,prod _ _ _ _ pt] at eq
  exact Fld.add_cancel (show W u l * (W v k * W p q) + W z q =
      W u l * (W v k * W p q) + testMinor W u v k l * W p q by
    rw [← eq]
    unfold testMinor
    fring)

theorem rival_observe (prod : ∀ x y p z, ContactProduct Q x y p z → ∀ k, W z k = W x y * W p k)
    (sum : ∀ x y z, IntrinsicSum Q x y z → ∀ k, W z k = W x k + W y k)
    (cols : ∀ u, ∃ i, ContactColumn Q x y u i)
    (all : ∀ u v k l i j, ContactColumn Q x y u i → ContactColumn Q x y v j →
      ∃ t, ContactMinor Q u v k l z t ∧ ContactMinor Q i j k l p t)
    (q u v k l : X) :
    testMinor W u v k l * W z q = testMinor (testColumn W x y) u v k l * W p q := by
  obtain ⟨i,ui⟩ := cols u
  obtain ⟨j,vj⟩ := cols v
  obtain ⟨t,zt,pt⟩ := all u v k l i j ui vj
  have eq := (rival_cross prod sum zt q).symm.trans (rival_cross prod sum pt q)
  unfold testMinor at eq
  rw [rival_linear prod sum ui,rival_linear prod sum ui,
    rival_linear prod sum vj,rival_linear prod sum vj] at eq
  exact eq

theorem rival_marks (w : rw_marked Q e o f M D P) (loop : Q e e) :
    (∀ p, ContactProduct Q e e p p) ∧
    (∀ p, ContactMinor Q e f e f p p) ∧
    (∀ x y u, ∃ i, ContactColumn Q x y u i) := by
  refine ⟨fun _ => (bare_product w loop (ap_scalar w am_unit)).mpr am_one_left,
    fun _ => (bare_basic w loop (wa_unit w)).mpr am_one_left,?_⟩
  intro x y u
  obtain ⟨i,ui⟩ := back_total w true x y u
  exact ⟨i,(bare_column w loop).mpr ui⟩

#print axioms rival_linear
#print axioms rival_cross
#print axioms rival_observe
#print axioms rival_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
