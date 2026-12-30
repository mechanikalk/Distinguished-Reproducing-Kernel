import BYmRead
import BYmEvery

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

/-- Restore the original prime input simultaneously at all outer primes.
    The depth of the row matters only on the remaining indices. -/
def BYmPass (Q : X → X → Prop) (e o : X) (F G : X → X → Prop) : Prop :=
  ∀ m, rc_count Q e o m → ¬ SameRow Q m o → ∃ b, rc_count Q e o b ∧
    ∀ n, rc_count Q e o n → ¬ SameRow Q n o → Within Q e o b n →
      ∃ r v, BYlCut Q e o n r ∧ BYmRead Q e o F G n r v ∧ BEBox Q e o m e n v

theorem bym_restore (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (fac : BBFactors Q e o G) (hn : rc_count Q e o n) (cut : BYlCut Q e o n r) :
    (∃ v, BYmRead Q e o F G n r v) ∧ ∀ v, BYmRead Q e o F G n r v →
      ∃ u t, BYlPart Q e o G n r u ∧ am_mul Q e o i u t ∧ BYmError Q e o G i n t ∧
        ∀ x, BOTotal Q e o G n x → IntrinsicSum Q v t x := by
  obtain ⟨hi,data⟩ := bo_layer w src path
  obtain ⟨⟨v,base⟩,give⟩ := bym_base w src one path fac hn cut
  refine ⟨⟨v,(bym_read w data hn cut).mp base⟩,?_⟩
  intro y read
  obtain ⟨hr,_,_,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
  obtain ⟨u,_,part,_⟩ := byl_packet w data hr rr hn nz
  obtain ⟨t,iu,_⟩ := am_total w (cd_axis w hi) u
  exact ⟨u,t,part,iu,bym_error w data hi hn cut part iu,
    fun x => give y u t x ((bym_read w data hn cut).mpr read) part iu⟩

theorem bym_pass (w : rw_marked Q e o f M D P)
    (src : BOData Q e o F) (one : F e e) (path : BORepeat Q e o F i G)
    (fac : BBFactors Q e o G) : BOThin Q e o G ↔ BYmPass Q e o F G := by
  obtain ⟨hi,data⟩ := bo_layer w src path
  constructor
  · intro thin m hm nm
    obtain ⟨d,hd,all⟩ := (bym_every w data hi).mp thin m hm nm
    refine ⟨d,hd,?_⟩
    intro n hn nn dn
    obtain ⟨r,cut⟩ := byl_choose w hn
    obtain ⟨⟨v,read⟩,give⟩ := bym_restore w src one path fac hn cut
    obtain ⟨u,t,_,_,err,add⟩ := give v read
    obtain ⟨x,full⟩ := bo_exists w (bo_sum_data w data) (rc_null am_refl) hn
    exact ⟨r,v,cut,read,all n x hn nn dn full v t err (add x full)⟩
  intro test
  apply (be_after w).mpr
  intro m hm nm
  obtain ⟨p,two⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨j,hj,pm⟩ := cd_mul w (rc_succ (count_one w) two) hm
  obtain ⟨b,hb,late⟩ := test j hj (aq_live w pm (ri_two_live w two) nm)
  have fit : BYmFit Q e o G i j b := by
    intro n x hn nn bn full
    obtain ⟨r,v,cut,read,box⟩ := late n hn nn bn
    obtain ⟨u,t,_,_,err,add⟩ := (bym_restore w src one path fac hn cut).2 v read
    exact ⟨v,t,err,add x full,box⟩
  obtain ⟨d,hd,all⟩ := bym_limit w data hi hm two pm hb fit
  exact ⟨d,hd,fun n x hn nn dn full => (all n x hn nn dn full).1⟩

#print axioms BYmPass
#print axioms bym_restore
#print axioms bym_pass
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
