import BYmLimit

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

/-- The threshold is fixed before the alternative reading is supplied. -/
def BYmEvery (Q : X → X → Prop) (e o : X) (G : X → X → Prop) (i : X) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ d, rc_count Q e o d ∧
    ∀ n x, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o d n → BOTotal Q e o G n x →
      ∀ v t, BYmError Q e o G i n t → IntrinsicSum Q v t x → BEBox Q e o m e n v

theorem bym_zero (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hi : rc_count Q e o i) (hn : rc_count Q e o n) : BYmError Q e o G i n o := by
  obtain ⟨r,cut⟩ := byl_choose w hn
  obtain ⟨hr,_,_,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨_,v,_,mass,_⟩ := byl_packet w data hr rr hn nz
  have hv := bsz_div_scan w (fun _ _ _ _ term => term.1) mass
  obtain ⟨l,hl,iv⟩ := cd_mul w hi hv
  exact ⟨r,v,l,cut,mass,iv,o,rc_null am_refl,
    ⟨l,hl,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,.inl am_refl⟩

theorem bym_every (w : rw_marked Q e o f M D P) (data : BOData Q e o G)
    (hi : rc_count Q e o i) : BOThin Q e o G ↔ BYmEvery Q e o G i := by
  refine (be_after w).trans ?_
  constructor
  · intro thin m hm nm
    obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
    obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
    obtain ⟨b,hb,late⟩ := thin j hj (aq_live w pm (ri_two_live w two) nm)
    obtain ⟨d,hd,all⟩ := bym_limit w data hi hm two pm hb
      (fun n x hn nn bn full => ⟨x,o,bym_zero w data hi hn,
        (rc_add_zero w am_refl).mpr am_refl,late n x hn nn bn full⟩)
    exact ⟨d,hd,fun n x hn nn dn full => (all n x hn nn dn full).2⟩
  intro every m hm nm
  obtain ⟨d,hd,all⟩ := every m hm nm
  exact ⟨d,hd,fun n x hn nn dn full => all n x hn nn dn full x o (bym_zero w data hi hn)
    ((rc_add_zero w am_refl).mpr am_refl)⟩

#print axioms BYmEvery
#print axioms bym_zero
#print axioms bym_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
