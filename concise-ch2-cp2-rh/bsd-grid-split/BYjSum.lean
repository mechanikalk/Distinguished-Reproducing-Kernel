import BYjWeight
import BYjCost
import BSmSize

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

/-- Sum only the price of a prime, even if the observation can
    depend on the endpoint and makes no contribution at that prime. -/
theorem byj_sum (w : rw_marked Q e o f M D P) (hb : rc_count Q e o b)
    (each : ∀ p v, rc_count Q e o p → ¬ SameRow Q p o → F p v →
      Box Q e o v b ∧ (¬ CountPrime Q e o p → SameRow Q v o))
    (scan : BOScan Q e o F o n u)
    (tally : BOScan Q e o (BFsKeep Q o (CountPrime Q e o) (BAOnes Q e)) o n a)
    (ba : am_mul Q e o b a y) : Box Q e o u y := by
  have prime := bfs_keep w (ba_ones w) (bpg_prime w)
  refine scan (fun i v => ∀ c z, BOScan Q e o (BFsKeep Q o (CountPrime Q e o)
    (BAOnes Q e)) o i c → am_mul Q e o b c z → Box Q e o v z) ?_ ?_ a y tally ba
  · intro i v io vo c z cnt bz
    have zo := (am_zero w bz).mpr (.inr (bk_empty w io cnt))
    exact ⟨z,rc_null zo,bo_inside w,.inl (am_trans vo (am_rev zo))⟩
  intro i p x v hi prev ip step c z cnt bz
  have hp := rc_succ hi ip
  have np := roc_live w hi ip
  obtain ⟨_,t,pt,xt⟩ := step.resolve_right (fun miss => miss.1 (cd_zero w hp am_refl))
  obtain ⟨d,old⟩ := bo_exists w prime (rc_null am_refl) hi
  obtain ⟨l,bd,_⟩ := am_total w (cd_axis w hb) d
  have left := prev d l old bd
  obtain ⟨box,zero⟩ := each p t hp np pt
  rcases (bpg_prime w).1 p hp np with hit|miss
  · have add := bk_next w prime hi ip old (v:=e) (.inl ⟨hit,am_refl⟩) cnt
    exact be_plus w left box xt (ag_distrib w add bd (am_one_right w (cd_axis w hb)) bz)
  have add := bk_next w prime hi ip old (v:=o) (.inr ⟨miss,am_refl⟩) cnt
  exact be_plus w left ⟨o,rc_null am_refl,bo_inside w,.inl (zero miss)⟩ xt
    (ag_distrib w add bd (am_zero_right w (cd_axis w hb)) bz)

/-- Keep the sign until after multiplying the two actual readings. -/
theorem byj_charge (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hk : rc_count Q e o k) (linear : BGrLinear Q e o k G)
    (weight : BYjWeight Q e o F) (hn : rc_count Q e o n)
    (nn : am_mul Q e o n n s) (ns : am_mul Q e o n s u) (ku : am_mul Q e o k u b)
    (hp : rc_count Q e o p) (np : ¬ SameRow Q p o)
    (term : BLAt Q e o G F n p x) :
    Box Q e o x b ∧ (¬ CountPrime Q e o p → SameRow Q x o) := by
  obtain ⟨t,v,pt,obs,tv⟩ := term
  obtain ⟨ht,⟨prime,m,pp,tm⟩|to'⟩ := weight p t hp np pt
  · exact ⟨byj_cost w data hk linear hn hp np ht pp tm obs tv nn ns ku,
      fun no => (no prime).elim⟩
  have xo := (am_zero w tv).mpr (.inl to')
  have hb := count_mul w hk (count_mul w hn (count_mul w hn hn nn) ns) ku
  exact ⟨⟨o,rc_null am_refl,⟨b,hb,an_swap w ((rc_add_zero w am_refl).mpr am_refl)⟩,.inl xo⟩,
    fun _ => xo⟩

#print axioms byj_sum
#print axioms byj_charge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
