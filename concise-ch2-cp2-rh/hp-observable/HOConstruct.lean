import HOMetric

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

theorem ho_resp_move (w : rw_marked Q e o f M D P) (rsp : HORsp Q e o r B x) (eq : SameRow Q x y) :
    HORsp Q e o r B y := by
  obtain ⟨u,v,pair,rx,neg⟩ := rsp
  exact ⟨u,v,ho_move w pair eq am_refl,am_move w rx am_refl eq am_refl,neg⟩

theorem ho_forward (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (left : HOAt Q e o A o x) (right : HORsp Q e o r E x) :
    HTForth Q e o (HOSum Q o) (HOEdge Q e o K L p) A E := by
  obtain ⟨φ,ρ,mem,atφ,atρ⟩ := ho_realize w k' l' pr x
  have go := ht_original w (ho_idx w) mem
  have re : Aligned Q e E.1 := by
    obtain ⟨_,_,pair,_⟩ := right
    exact ad_axis w pair.1
  refine ⟨ad_axis w left.1,re,?_⟩
  intro B C back a b eb ac
  obtain ⟨u,rb⟩ := ht_read_total (A:=(e,ρ)) (B:=B) w (ho_idx w) am_unit back.1
  obtain ⟨v,xc⟩ := ht_read_total (A:=(e,φ)) (B:=C) w (ho_idx w) am_unit back.2.1
  have au := ho_same_rsp w right atρ back.1 a u eb rb
  have bv := ho_ext w left atφ back.2.1 b v ac xc
  exact am_trans au (am_trans (go.2.2 _ _ back u v rb xc) (am_rev bv))

theorem ho_backward (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (left : HORsp Q e o r B y) (right : HOAt Q e o C o z) (qy : am_mul Q e o q y z) :
    HTBack Q e o (HOSum Q o) (HOEdge Q e o K L p) B C := by
  have rb : Aligned Q e B.1 := by
    obtain ⟨_,_,pair,_⟩ := left
    exact ad_axis w pair.1
  refine ⟨rb,ad_axis w right.1,?_⟩
  intro φ ρ mem a b cφ bρ
  obtain ⟨x,atφ,atρ⟩ := ho_member w k' l' pr mem
  obtain ⟨m,yx,_⟩ := ap_total w y x
  have qb := ho_out_read w pr pn en left atρ yx bρ
  exact ap_unique w (ho_in_read w right atφ cφ) (ap_linear w yx qy qb)

/-- The original relation accepts the calculated output, with any
    representatives of both slot readings. -/
theorem ho_make (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (left : HORep Q e o r U x y) (right : HORep Q e o r V z t)
    (qy : am_mul Q e o q y z) (tx : SameRow Q t x) :
    HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V :=
  ⟨(ho_space w k' l' pr).mpr ⟨x,y,left⟩,(ho_space w k' l' pr).mpr ⟨z,t,right⟩,
    ho_forward w k' l' pr left.1 (ho_resp_move w right.2 tx),
    ho_backward w k' l' pr pn en left.2 right.1 qy⟩

theorem ho_total (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (rep : HORep Q e o r U x y) :
    ∃ V z, HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V ∧ HORep Q e o r V z x ∧ am_mul Q e o q y z := by
  obtain ⟨z,qy,_⟩ := am_total w (am_star_axis w (ro_self w (ho_positive w pr pn en).1)) y
  obtain ⟨V,right⟩ := ho_present w k' l' pr z x
  exact ⟨V,z,ho_make w k' l' pr pn en rep right qy am_refl,right,qy⟩

theorem ho_exists (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q) (space : HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) U) :
    ∃ V, HOAction Q e o (HOSum Q o) (HOEdge Q e o K L p) U V := by
  obtain ⟨x,y,rep⟩ := (ho_space w k' l' pr).mp space
  obtain ⟨V,_,uv,_⟩ := ho_total w k' l' pr pn en rep
  exact ⟨V,uv⟩

#print axioms ho_resp_move
#print axioms ho_forward
#print axioms ho_backward
#print axioms ho_make
#print axioms ho_total
#print axioms ho_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
