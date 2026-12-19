import HMEdge
import HMLaw

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {N₁ O₁ U₁ V₁ Z₁ : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}

/-- On one edge the two orbit readings suffice to keep either root.
    The converse uses only the square law of the original action. -/
theorem hm_edge_exact (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (unit : HORep Q e o r N₁ e o) (next : HORep Q e o r O₁ o e)
    (act : HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) N₁ O₁) :
    (∃ U V, HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
      (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N₁) h U V) ↔
      am_mul Q e o h h q := by
  have idx := ho_idx w
  constructor
  · rintro ⟨U,V,ev⟩
    exact (ho_live w k' l' pr pn en).mp ⟨U,V,hm_full w idx ev⟩
  intro hh
  have total := fun U => ho_exists (U:=U) w k' l' pr pn en
  have inv := hm_invariant w idx total act.1
  have start := hm_seed_core act.1
  have step := hm_stable w idx total act.1 start act
  obtain ⟨U,rep⟩ := ho_present w k' l' pr h e
  obtain ⟨V,_,uv,_⟩ := ho_total w k' l' pr pn en rep
  obtain ⟨s,_,hs,_⟩ := am_star_total w (ad_axis w hh)
  have core : HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N₁ U := by
    apply hm_join_reads (a:=s) w idx start step uv.1
    intro B seen x y z bn bo bu
    obtain ⟨_,_,state⟩ := (ho_space w k' l' pr).mp seen
    exact hm_edge_read w pr pn en unit next rep state hs bn bo bu
  have ev := (ho_eigen w k' l' pr pn en rep).mpr
    ⟨uv,am_one_live w,am_one_right w (ad_axis w hh),hh⟩
  exact ⟨U,V,hm_narrow inv core (hm_stable w idx total act.1 core uv) ev⟩

/-- On the same graph the second moment of the seed fixes the entire
    original prime trace. The determined action has precisely its zeros. -/
def HMPrime (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i p n q : X) : Prop :=
  ∃ N O, HMProbe Q e o HOPlaces (HOSum Q o) (HOEdge Q e o K L p) (fun _ b => b) N ∧
    HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) N O ∧
    HTPair Q e o (HOSum Q o) O O q ∧ IntrinsicSum Q e n q ∧
    HMLaw Q e o HOPlaces (HOSum Q o) (HOEdge Q e o K L p) N ∧
    (∀ h, (∃ U V, HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
      (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) h U V) ↔ am_mul Q e o h h q) ∧
    (∀ h d a, am_mul Q e o i h d → am_mul Q e o h h a →
      (∀ t, ProbeTrace Q e o K L i d p t ↔ IntrinsicSum Q a t q) ∧
      (ProbeTrace Q e o K L i d p o ↔ ∃ U V, HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
        (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) h U V)) ∧
    ∃ h g U V Y Z, IntrinsicSum Q h g o ∧ ¬ SameRow Q h g ∧
      HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
        (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) h U V ∧
      HMEigen Q e o (HOSum Q o) (HOEdge Q e o K L p)
        (HMCore Q e o (HOSum Q o) (HOEdge Q e o K L p) N) g Y Z ∧
      ∃ m, HTPair Q e o (HOSum Q o) U Y m ∧ SameRow Q m o

theorem hm_prime (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) (hp : PrimeEquation Q e o i p)
    (norm : NormAt Q e o p n) (en : IntrinsicSum Q e n q) : HMPrime Q e o K L i p n q := by
  obtain ⟨r,pr,pn⟩ := norm
  obtain ⟨N,O,unit,next,seed,act,oo⟩ := hm_edge_seed w k' l' pr pn en
  have edge := fun h => hm_edge_exact (h:=h) w k' l' pr pn en unit next act
  refine ⟨N,O,seed,act,oo,en,hm_law w (ho_idx w) (fun _ => ho_exists w k' l' pr pn en) seed.1,edge,?_,?_⟩
  · intro h d a ih hh
    obtain ⟨all,zero⟩ := hj_compare w k' l' hi hp pr pn en ih hh
    exact ⟨all,zero.trans ((ho_live w k' l' pr pn en).trans (edge h).symm)⟩
  obtain ⟨h,g,hg,diff,_,_,hh,gg,_⟩ := ho_roots w k' l' pr pn en
  obtain ⟨U,V,one⟩ := (edge h).mpr hh
  obtain ⟨Y,Z,two⟩ := (edge g).mpr gg
  have idx := ho_idx w
  obtain ⟨m,pair⟩ := ht_pair_total w idx (ho_valid one.1.1.1) (ho_valid two.1.1.1)
  exact ⟨h,g,U,V,Y,Z,hg,diff,one,two,m,pair,ht_orthogonal w idx
    (hk_full w idx (hm_full w idx one)).1 (hk_full w idx (hm_full w idx two)).1 diff pair⟩

/-- Existence of an actual prime, two eigenstates and the complete
    two-way comparison with its original trace on that same solution. -/
def HMExample (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) (i : X) : Prop :=
  ∃ p n q, IntrinsicSum Q e i p ∧ IntrinsicSum Q e e n ∧ PrimeEquation Q e o i p ∧
    NormAt Q e o p n ∧ IntrinsicSum Q e n q ∧ HMPrime Q e o K L i p n q

theorem hm_example (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hi : Turn Q e o i) : HMExample Q e o K L i := by
  obtain ⟨p,n,ei,two,norm,atom⟩ := first_atom w hi
  have hp := (prime_iff_atom w hi).mpr atom
  obtain ⟨q,en⟩ := (an_group w).reversible.toProbeSum.total e n
  exact ⟨p,n,q,ei,two,hp,norm,en,hm_prime w k' l' hi hp norm en⟩

#print axioms hm_edge_exact
#print axioms HMPrime
#print axioms hm_prime
#print axioms HMExample
#print axioms hm_example
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
