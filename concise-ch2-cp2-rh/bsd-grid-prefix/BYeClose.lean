import BYeHigh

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

/-- Compare only the second outputs on the two adjacent prefixes.
    Counts, cell membership and line tests are absent from the comparison. -/
def BYeClose (Q : X → X → Prop) (e o : X) (F G : X → Prop) (t k : X) : Prop :=
  ∃ n a b c d x y u v i j, rc_count Q e o n ∧ IntrinsicSum Q n e t ∧
    CountRead Q e o F n a x ∧ CountRead Q e o F t b y ∧
    CountRead Q e o G n c u ∧ CountRead Q e o G t d v ∧
    IntrinsicSum Q u i x ∧ IntrinsicSum Q v j y ∧ Box Q e o i k ∧ Box Q e o j k

theorem bye_self (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hp : CountPrime Q e o p)
    (high : BYeHigh Q e o m t) (hk : rc_count Q e o k) :
    BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L A B p) t k := by
  obtain ⟨n,_,hn,nt,_⟩ := high
  obtain ⟨a,x,l,_⟩ := bye_scan w kc lc hA hB hp hn
  obtain ⟨b,y,r,_⟩ := bye_scan w kc lc hA hB hp (rc_succ hn nt)
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have small : Box Q e o o k := ⟨o,rc_null am_refl,⟨k,hk,(zero k).1⟩,.inl am_refl⟩
  exact ⟨n,a,b,a,b,x,y,x,y,o,o,hn,nt,l,r,l,r,(zero x).2,(zero y).2,small,small⟩

/-- A missed hit would change the error by exactly t, which exceeds 2k. -/
theorem bye_close (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (high : BYeHigh Q e o m t) (hit : BBHit Q e o f K L A B p t)
    (kk : IntrinsicSum Q k k r) (rr : IntrinsicSum Q r r s) (sm : Within Q e o s m)
    (close : BYeClose Q e o (BBHit Q e o f K L A B p) (BBHit Q e o f K L E J p) t k) :
    BBHit Q e o f K L E J p t := by
  obtain ⟨n,a,b,c,d,x,y,u,v,i,j,hn,nt,l,r',l',last,ui,vj,bi,bj⟩ := close
  rcases bye_step w kc lc hn nt l' last with got|⟨_,_,uv⟩
  · exact got.1
  rcases bye_step w kc lc hn nt l r' with ⟨_,_,xt⟩|miss
  · obtain ⟨z,it⟩ := (an_group w).reversible.toProbeSum.total i t
    have zj := (an_group w).cancel ((ag_rows w uv am_refl am_refl).mp (az_rotate w ui it xt)) vj am_refl
    have ti := (ag_rows w am_refl am_refl zj).mp (an_swap w it)
    exact (bye_large w high rr sm (bq_box_diff w bj bi ti kk)).elim
  exact (miss.1 hit).elim

#print axioms BYeClose
#print axioms bye_self
#print axioms bye_close
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
