import HOAdjoint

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

/-- Scale the coordinate readings without choosing new names for
    individual points in a table. -/
theorem ho_scale_at (w : rw_marked Q e o f M D P) (pair : HOAt Q e o A x y)
    (hx : am_mul Q e o h x u) (hy : am_mul Q e o h y v)
    (ha : am_mul Q e o h A.1 a) :
    HOAt Q e o (a,A.2) u v :=
  ⟨am_compose w ha pair.1 hx,am_compose w ha pair.2 hy⟩

theorem ho_scale_rsp (w : rw_marked Q e o f M D P) (rsp : HORsp Q e o r B x)
    (hx : am_mul Q e o h x u) (hb : am_mul Q e o h B.1 b) :
    HORsp Q e o r (b,B.2) u := by
  obtain ⟨t,y,pair,rx,neg⟩ := rsp
  have rh := ad_axis w hx
  obtain ⟨l,ht,_⟩ := am_total w rh t
  obtain ⟨v,hy,_⟩ := am_total w rh y
  exact ⟨l,v,ho_scale_at w pair hx hy hb,packet_commute w hx rx ht,
    ag_distrib w neg ht hy (am_zero_right w rh)⟩

/-- Agreement in the two coordinates supplies the scaling law on
    all original tables, even on tests outside the observed space. -/
theorem ho_scale (w : rw_marked Q e o f M D P) (one : HORep Q e o r U x y)
    (two : HORep Q e o r V z t) (hx : am_mul Q e o h x z) (hy : am_mul Q e o h y t)
    (valid : HTValid Q e W) (uw : HTPair Q e o (HOSum Q o) U W m)
    (vw : HTPair Q e o (HOSum Q o) V W n) : am_mul Q e o h m n := by
  have rh := ad_axis w hx
  obtain ⟨a,ha,_⟩ := am_total w rh U.1.1
  obtain ⟨b,hb,_⟩ := am_total w rh U.2.1
  have left := ho_scale_at w one.1 (am_zero_right w rh) hx ha
  have right := ho_scale_rsp w one.2 hy hb
  obtain ⟨i,j,ui,uj,ij⟩ := uw
  obtain ⟨c,d,vc,vd,cd⟩ := vw
  obtain ⟨u,hi,_⟩ := am_total w rh i
  obtain ⟨v,hj,_⟩ := am_total w rh j
  have uc := ho_ext w left two.1 valid.1 u c (ht_read_scale w ha ui hi) vc
  have vd' := ho_same_rsp w right two.2 valid.2 v d (ht_read_scale w hb uj hj) vd
  obtain ⟨l,hm,_⟩ := am_total w rh m
  have ln := (an_group w).single
    ((ag_rows w uc vd' am_refl).mp (ag_distrib w ij hi hj hm)) cd
  exact am_move w hm am_refl am_refl ln

/-- The observable tests alone force both coordinate equations. -/
theorem ho_scaled (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (pr : am_star Q e o p r) (pn : am_mul Q e o p r n) (en : IntrinsicSum Q e n q)
    (one : HORep Q e o r U x y) (two : HORep Q e o r V z t) (rh : Aligned Q e h)
    (test : ∀ W, HOSpace Q e o (HOSum Q o) (HOEdge Q e o K L p) W → ∀ a b, HTPair Q e o (HOSum Q o) U W a →
      HTPair Q e o (HOSum Q o) V W b → am_mul Q e o h a b) :
    am_mul Q e o h x z ∧ am_mul Q e o h y t := by
  obtain ⟨u,hx,_⟩ := am_total w rh x
  obtain ⟨v,hy,_⟩ := am_total w rh y
  obtain ⟨Y,third⟩ := ho_present w k' l' pr u v
  suffices eq : SameRow Q u z ∧ SameRow Q v t from
    ⟨am_move w hx am_refl am_refl eq.1,am_move w hy am_refl am_refl eq.2⟩
  refine ho_separate w k' l' pr pn en third two ?_
  intro W space
  have rw := ho_valid space
  obtain ⟨a,uw⟩ := ht_pair_total w (ho_idx w)
    (ho_valid ((ho_space w k' l' pr).mpr ⟨x,y,one⟩)) rw
  obtain ⟨b,vw⟩ := ht_pair_total w (ho_idx w)
    (ho_valid ((ho_space w k' l' pr).mpr ⟨z,t,two⟩)) rw
  obtain ⟨c,yw⟩ := ht_pair_total w (ho_idx w)
    (ho_valid ((ho_space w k' l' pr).mpr ⟨u,v,third⟩)) rw
  have bc := am_congr w (test W space a b uw vw) (ho_scale w one third hx hy rw uw yw)
    am_refl am_refl
  obtain ⟨i,j,low,high,ij⟩ := vw
  exact ⟨c,yw,i,j,low,high,(ag_rows w am_refl am_refl bc).mp ij⟩

#print axioms ho_scale_at
#print axioms ho_scale_rsp
#print axioms ho_scale
#print axioms ho_scaled
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
