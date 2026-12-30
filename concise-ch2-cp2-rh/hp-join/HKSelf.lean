import HKDomain

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X}
variable {α : Type} {I : α → Prop} {F : (α → X → Prop) → X → Prop}
variable {R : (α → X) → (α → X) → Prop}
variable {U V W Y Z : (X × (α → X)) × (X × (α → X))}

/-- Totality on the observed space is equivalent to two independent
    existence statements. A forward partner is automatically seen.
    The reverse partner must be seen among the inputs. -/
theorem hk_total_iff (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F) :
    (∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) ↔
      (∀ A, HOSeen Q e o F (fun φ => ∃ ρ, R φ ρ) A → ∃ E, HTForth Q e o F R A E) ∧
      (∀ B, HOSeen Q e o F (fun ρ => ∃ φ, R φ ρ) B →
        ∃ C, HTBack Q e o F R B C ∧ HOSeen Q e o F (fun φ => ∃ ρ, R φ ρ) C) := by
  constructor
  · intro total
    let N : X × (α → X) := (o,fun _ => o)
    have blank : ∀ T, HOSeen Q e o F T N :=
      fun _ => ⟨am_null w,fun _ _ _ _ read => ht_read_zero w read (.inr am_refl)⟩
    constructor
    · intro A seen
      obtain ⟨V,act⟩ := total (A,N) ⟨seen,blank _⟩
      exact ⟨V.2,act.2.2.1⟩
    intro B seen
    obtain ⟨V,act⟩ := total (N,B) ⟨blank _,seen⟩
    exact ⟨V.1,act.2.2.2,act.2.1.1⟩
  rintro ⟨forward,reverse⟩ U space
  obtain ⟨E,go⟩ := forward U.1 space.1
  obtain ⟨C,back,seen⟩ := reverse U.2 space.2
  exact ⟨(C,E),space,⟨seen,(ho_ends w idx go).2⟩,go,back⟩

theorem hk_symmetry (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (uv : HOAction Q e o F R U V) : HOTest Q e o F R U V :=
  ⟨uv.1,uv.2.1,fun W Y wy => (ht_symmetric w idx uv.2.2).2.2 W Y wy.2.2⟩

/-- Two adjoint candidates agree as soon as both candidates are
    available as test inputs. The comparison uses only those two tests. -/
theorem hk_only (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (uv : HOTest Q e o F R U V) (uy : HOTest Q e o F R U Y)
    (vw : HOAction Q e o F R V W) (yz : HOAction Q e o F R Y Z) :
    HKSame Q e o I V Y := by
  have ru := ho_valid uv.1
  have rv := ho_valid uv.2.1
  have ry := ho_valid uy.2.1
  obtain ⟨a,vv⟩ := ht_pair_total w idx rv rv
  obtain ⟨b,yy⟩ := ht_pair_total w idx ry ry
  obtain ⟨c,vy⟩ := ht_pair_total w idx rv ry
  obtain ⟨d,yv⟩ := ht_pair_total w idx ry rv
  obtain ⟨p,uw⟩ := ht_pair_total w idx ru (ho_valid vw.2.1)
  obtain ⟨q,uz⟩ := ht_pair_total w idx ru (ho_valid yz.2.1)
  have ad := am_trans (uv.2.2 V W vw a p vv uw) (am_rev (uy.2.2 V W vw d p yv uw))
  have bc := am_trans (uy.2.2 Y Z yz b q yy uz) (am_rev (uv.2.2 Y Z yz c q vy uz))
  obtain ⟨_,t,_,diag,cross,gap,_,test⟩ := hk_pair_gap w idx vv yy vy yv
  have grp := an_group w
  have st := grp.single ((ag_rows w ad bc am_refl).mp diag) (an_swap w cross)
  exact test.mp (grp.cancel gap (grp.reversible.toProbeSum.zero (ra_origin w) t).2 st)

/-- When every observed input has an observed output, the restricted
    relation equals its full adjoint on that same observed space. -/
theorem hk_self (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V) :
    HOAction Q e o F R U V ↔ HOTest Q e o F R U V := by
  refine ⟨hk_symmetry w idx,?_⟩
  intro test
  obtain ⟨Y,act⟩ := total U test.1
  obtain ⟨_,yz⟩ := total Y act.2.1
  obtain ⟨_,vw⟩ := total V test.2.1
  have same := hk_only w idx (hk_symmetry w idx act) test yz vw
  exact ⟨test.1,test.2.1,hk_replace w idx act.2.2 (ho_valid test.2.1) same⟩

/-- Totality supplies a continuation for each possible output. -/
theorem hk_unique (w : rw_marked Q e o f M D P) (idx : IndexSum Q o I F)
    (total : ∀ U, HOSpace Q e o F R U → ∃ V, HOAction Q e o F R U V)
    (uv : HOAction Q e o F R U V) (uy : HOAction Q e o F R U Y) : HKSame Q e o I V Y := by
  obtain ⟨W,vw⟩ := total V uv.2.1
  obtain ⟨Z,yz⟩ := total Y uy.2.1
  exact hk_single (U:=U) (R:=R) w idx ⟨uv.2.2,W,vw.2.2⟩ ⟨uy.2.2,Z,yz.2.2⟩

#print axioms hk_total_iff
#print axioms hk_symmetry
#print axioms hk_only
#print axioms hk_self
#print axioms hk_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
