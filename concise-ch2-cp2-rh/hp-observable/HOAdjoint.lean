import HOConstruct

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

variable {φ ψ ρ σ : (X → X → X) → X}
variable {A B C E G J N P' S : X × ((X → X → X) → X)}
variable {U V W Y Z : (X × ((X → X → X) → X)) × (X × ((X → X → X) → X))}
variable {l x' y' z' p' q' u' v' a' b' c' d' : X}

/-- Compare two observed states by testing with each recovered point,
    in one slot at a time. The positive response weight cancels. -/
theorem ho_separate (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (one : HORep Q e o r U x y) (two : HORep Q e o r V z t)
    (same : ∀ W, HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) W →
      ∃ a, HTPair Q e o (HOSum Q o) U W a ∧ HTPair Q e o (HOSum Q o) V W a) :
    SameRow Q x z ∧ SameRow Q y t := by
  have compare : ∀ u, (∃ a, ap_value Q e o x u a ∧ ap_value Q e o z u a) ∧
      (∃ b, ap_value Q e o y u b ∧ ap_value Q e o t u b) := by
    intro u
    obtain ⟨W,w₁⟩ := ho_present w k' l' pr u o
    obtain ⟨Y,w₂⟩ := ho_present w k' l' pr o u
    obtain ⟨a,ua,va⟩ := same W ((ho_space w k' l' pr).mpr ⟨u,o,w₁⟩)
    obtain ⟨b,ub,vb⟩ := same Y ((ho_space w k' l' pr).mpr ⟨o,u,w₂⟩)
    obtain ⟨c,yu,qc⟩ := ho_second w pr pn en one w₂ ub
    obtain ⟨d,tu,qd⟩ := ho_second w pr pn en two w₂ vb
    have dc := (am_cancel w (ho_positive w pr pn en).2 qd qc).mpr am_refl
    exact ⟨⟨a,ho_first w pr pn en one w₁ ua,ho_first w pr pn en two w₁ va⟩,
      ⟨c,yu,ap_compat w tu am_refl am_refl dc⟩⟩
  obtain ⟨b,frame,_⟩ := frame_complete w (ap_scalar w am_unit) (am_one_live w)
  obtain ⟨⟨_,xe,ze⟩,⟨_,ye,te⟩⟩ := compare e
  obtain ⟨⟨_,xb,zb⟩,⟨_,yb,tb⟩⟩ := compare b
  exact ⟨frame_separates w frame xe ze xb zb,frame_separates w frame ye te yb tb⟩

theorem ho_symmetry (w : rw_marked Q e o f M D P) (act : HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V) :
    HOTest Q e o (HOSum Q o) (HOEdge Q e o K L p) U V :=
  ⟨act.1,act.2.1,fun W Y wy => (ht_symmetric w (ho_idx w) act.2.2).2.2 W Y wy.2.2⟩

/-- Every candidate passing the restricted adjoint test agrees with
    every actual output. Existence is needed for every test input. -/
theorem ho_only (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (test : HOTest Q e o (HOSum Q o) (HOEdge Q e o K L p) U V) (act : HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U Y)
    (left : HORep Q e o r V x y) (right : HORep Q e o r Y u v) :
    SameRow Q x u ∧ SameRow Q y v := by
  refine ho_separate w k' l' pr pn en left right ?_
  intro W valid
  obtain ⟨Z,wz⟩ := ho_exists w k' l' pr pn en valid
  obtain ⟨a,vw⟩ := ht_pair_total w (ho_idx w) (ho_valid test.2.1) (ho_valid valid)
  obtain ⟨b,yw⟩ := ht_pair_total w (ho_idx w) (ho_valid act.2.1) (ho_valid valid)
  obtain ⟨c,uz⟩ := ht_pair_total w (ho_idx w) (ho_valid test.1) (ho_valid wz.2.1)
  have ac := test.2.2 W Z wz a c vw uz
  have bc := (ho_symmetry w act).2.2 W Z wz b c yw uz
  obtain ⟨i,j,low,high,ij⟩ := yw
  exact ⟨a,vw,i,j,low,high,(ag_rows w am_refl am_refl (am_trans bc (am_rev ac))).mp ij⟩

theorem ho_law (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (one : HORep Q e o r U x y) (two : HORep Q e o r V z t)
    (test : HOTest Q e o (HOSum Q o) (HOEdge Q e o K L p) U V) : am_mul Q e o q y z ∧ SameRow Q t x := by
  obtain ⟨Y,u,act,right,qy⟩ := ho_total w k' l' pr pn en one
  have eq := ho_only w k' l' pr pn en test act two right
  exact ⟨am_move w qy am_refl am_refl (am_rev eq.1),eq.2⟩

/-- Equality with the adjoint computed entirely on the observed space. -/
theorem ho_self (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) :
    HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ↔ HOTest Q e o (HOSum Q o) (HOEdge Q e o K L p) U V := by
  refine ⟨ho_symmetry w,?_⟩
  intro test
  obtain ⟨x,y,one⟩ := (ho_space w k' l' pr).mp test.1
  obtain ⟨z,t,two⟩ := (ho_space w k' l' pr).mp test.2.1
  have law := ho_law w k' l' pr pn en one two test
  exact ho_make w k' l' pr pn en one two law.1 law.2

/-- Two steps act by the same scalar on both observed coordinates. -/
theorem ho_square (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (uv : HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V) (vw : HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) V W)
    (one : HORep Q e o r U x y) (two : HORep Q e o r W z t) :
    am_mul Q e o q x z ∧ am_mul Q e o q y t := by
  obtain ⟨u,v,mid⟩ := (ho_space w k' l' pr).mp uv.2.1
  have a := ho_law w k' l' pr pn en one mid (ho_symmetry w uv)
  have b := ho_law w k' l' pr pn en mid two (ho_symmetry w vw)
  exact ⟨am_move w b.1 am_refl a.2 am_refl,am_move w a.1 am_refl am_refl (am_rev b.2)⟩

#print axioms ho_separate
#print axioms ho_symmetry
#print axioms ho_only
#print axioms ho_law
#print axioms ho_self
#print axioms ho_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
