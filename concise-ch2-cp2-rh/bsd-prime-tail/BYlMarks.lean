import BYlRange
import BQrCollect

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

/-- One span and one set of marked pairs at all sufficiently late
    endpoints. Use only primes above the endpoint's own cutoff. -/
def BYlMarks (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop)
    (A B h : X) (G : X → X → Prop) : Prop :=
  ∃ C H b, rc_count Q e o b ∧
    ∀ n r, rc_count Q e o n → Within Q e o b n → BYlCut Q e o n r →
      ∀ p x, CountPrime Q e o p → ¬ Within Q e o p r → Within Q e o p n →
        BLWeight Q e o G p x →
        ¬ CountDvd Q e o p h ∧
        ∃ m a s, am_mul Q e o p p m ∧ BGdPath Q e o f K L A B p m C H ∧
          CountRead Q e o (BVLeft Q e o A B p H) m a s ∧ SameRow Q a x

/-- Every sufficiently late prime is tested at its own endpoint,
    since twice the cutoff fits there. -/
theorem byl_marks (w : rw_marked Q e o f M D P)
    (sol : rax_solution Q e K L) (ee : Q e e)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lc : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BORepeat Q e o (BUCoeff Q e o A B h) i G) :
    BUIndependent Q e o A B i ↔ BYlMarks Q e o f K L A B h G := by
  refine (bqr_marks w sol ee kc lc hA hB mask nh path).trans ?_
  constructor
  · rintro ⟨C,H,b,hb,all⟩
    obtain ⟨c,hc,late⟩ := byl_range w hb
    refine ⟨C,H,c,hc,?_⟩
    intro n r hn cn cut p x hp large pn wx
    obtain ⟨hr,_,z,_,_,_,rr,nz,_⟩ := byl_cut w hn cut
    obtain ⟨v,_,br⟩ := cd_mul w hb hr
    exact all r z p x hr (late n r v hn cn cut br).1 rr hp large (within_trans w pn nz) wx
  rintro ⟨C,H,b,hb,all⟩
  obtain ⟨k,two⟩ := (an_group w).reversible.toProbeSum.total e e
  have hk := rc_succ (count_one w) two
  obtain ⟨c,hc,late⟩ := byl_range w hk
  obtain ⟨d,hd,after⟩ := bb_middle_after w hb hc
  refine ⟨C,H,d,hd,?_⟩
  intro r z p x hr dr _ hp large _ wx
  have rp : Within Q e o r p := by
    obtain ⟨u,hu,add⟩ := rc_distance w hr hp.1
    exact ⟨u,hu,add.resolve_right (fun pr => large ⟨u,hu,pr⟩)⟩
  obtain ⟨bp,cp,_⟩ := after p (within_trans w dr rp)
  obtain ⟨q,cut⟩ := byl_choose w hp.1
  obtain ⟨hq,nq,_⟩ := byl_cut w hp.1 cut
  obtain ⟨y,_,kq⟩ := cd_mul w hk hq
  have yp := (late p q y hp.1 cp cut kq).2
  have qy : Smaller Q e o q y := ⟨q,hq,nq,ad_right w (an_group w) two am_one_left am_one_left kq⟩
  exact all p q hp.1 bp cut p x hp (fun pq => read_no_back w qy (within_trans w yp pq))
    (bo_inside w) wx

#print axioms BYlMarks
#print axioms byl_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
