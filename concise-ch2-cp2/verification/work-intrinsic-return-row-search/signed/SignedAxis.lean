import SignedRigidity
import SignedInterior

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- The two self-readings agree only on the leading axis. -/
theorem hs_equal_self (w : rw_marked Q e o f M D P)
    (plus : hs_pair Q e o true a x a x r) (minus : hs_pair Q e o false a x a x r) :
    SameRow Q x o := by
  obtain ⟨_,_,_,_,ai,pi,xx,vt,pt⟩ := plus
  obtain ⟨_,_,_,_,aj,pj,yy,vs,qs⟩ := minus
  have pq := am_congr w pi pj am_refl (am_star_congr w ai aj am_refl)
  have ts := (an_group w).cancel ((ag_rows w pq am_refl am_refl).mp pt) qs am_refl
  have neg := (ag_rows w (am_rev (ap_unique w xx yy)) (am_rev (am_trans vt ts)) am_refl).mp vs
  exact (ah_anisotropic w xx).mp ((ro_proper w (ro_diag w xx) (ro_diag w xx) neg).1)

/-- On the leading axis the plane contribution vanishes. -/
theorem hs_leading (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o true a x b y r) (bi : am_star Q e o b i)
    (zero : SameRow Q x o ∨ SameRow Q y o) : am_mul Q e o a i r := by
  have plane : ap_value Q e o x y o := by
    rcases zero with xo|yo
    · exact ap_compat w (ap_zero w y) (am_rev xo) am_refl am_refl
    exact ap_null w ((am_is_zero w).mpr yo) x
  obtain ⟨t,prod,_⟩ := am_total w (hs_args w h).1 i
  have read : hs_pair Q e o true a x b y t :=
    ⟨i,t,o,o,bi,prod,plane,am_refl,((an_group w).reversible.toProbeSum.zero (ra_origin w) t).2⟩
  exact am_move w prod am_refl am_refl (hs_unique w read h)

/-- For a unit T on the leading axis, the product of the two compact
    comparisons through T is exactly the leading scalar product. -/
theorem hs_leading_product (w : rw_marked Q e o f M D P)
    (tt : hs_pair Q e o true c z c z e) (zo : SameRow Q z o)
    (leftRead : hs_pair Q e o true a x c z i) (tb : hs_pair Q e o true c z b y j)
    (bk : am_star Q e o b k) (ak : am_mul Q e o a k p) : am_mul Q e o i j p := by
  obtain ⟨l,rl,cl,_⟩ := am_star_total w (hs_args w tt).1
  have rk := am_star_axis w (am_star_rev w bk)
  have unit := hs_leading w tt cl (.inr zo)
  have al := hs_leading w leftRead cl (.inr zo)
  have ck := hs_leading w tb bk (.inl zo)
  have jl := am_compose w (aq_comm w ck rk) unit (am_one_right w rk)
  exact am_compose w al (aq_comm w jl rl) ak

/-- The second face is determined by three compact comparisons and
    the marked unit axis. H+ and H- sum to twice the leading product. -/
theorem hs_balance_faces (w : rw_marked Q e o f M D P)
    (tt : hs_form Q e o true T T e) (zo : SameRow Q T.2 o)
    (leftRead : hs_form Q e o true A T i) (tb : hs_form Q e o true T B j)
    (ab : hs_form Q e o true A B r) (ij : am_mul Q e o i j p)
    (pp : IntrinsicSum Q p p d) :
    hs_form Q e o false A B s ↔ IntrinsicSum Q r s d := by
  have forward {s : X} (h : hs_form Q e o false A B s) : IntrinsicSum Q r s d := by
    obtain ⟨_,_,_,_,bi,ai,xy,vt,rt⟩ := ab
    obtain ⟨_,_,_,_,bk,ak,uv,ng,su⟩ := h
    have qp := am_congr w (hs_leading_product w tt zo leftRead tb bi ai) ij am_refl am_refl
    have lp := am_congr w (hs_leading_product w tt zo leftRead tb bk ak) ij am_refl am_refl
    have neg := (ag_rows w (am_trans (ap_unique w uv xy) vt) am_refl am_refl).mp ng
    exact raq_medial w pp neg ((ag_rows w qp am_refl am_refl).mp rt)
      ((ag_rows w lp am_refl am_refl).mp su) ((an_group w).reversible.toProbeSum.zero (ra_origin w) d).2
  refine ⟨forward,?_⟩
  intro rs
  obtain ⟨_,h⟩ := hs_total w false (hs_args w ab).1 (hs_args w ab).2 A.2 B.2
  have eq := (an_group w).cancel (forward h) rs am_refl
  obtain ⟨b,c,u,v,bi,ai,xy,vt,cv⟩ := h
  exact ⟨b,c,u,v,bi,ai,xy,vt,(ag_rows w am_refl am_refl eq).mp cv⟩

/-- A purely relational test for the distinguished axis. The common
    self-reading need not be the unit. -/
theorem hs_axis_exact (w : rw_marked Q e o f M D P)
    (h : hs_form Q e o true T T r) :
    hs_form Q e o false T T r ↔ SameRow Q T.2 o := by
  refine ⟨hs_equal_self w h,?_⟩
  intro zo
  obtain ⟨i,_,ai,_⟩ := am_star_total w (hs_args w h).1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨i,r,o,o,ai,hs_leading w h ai (.inr zo),
    ap_null w ((am_is_zero w).mpr zo) T.2,(zero o).1,(zero r).2⟩

/-- The existential version also covers invalid input labels. -/
theorem hs_companion (w : rw_marked Q e o f M D P) (A B : X × X)
    (tt : hs_form Q e o true T T e) (zo : SameRow Q T.2 o) (s : X) :
    hs_form Q e o false A B s ↔
    ∃ r i j p d, hs_form Q e o true A B r ∧ hs_form Q e o true A T i ∧
      hs_form Q e o true T B j ∧ am_mul Q e o i j p ∧ IntrinsicSum Q p p d ∧
      IntrinsicSum Q r s d := by
  constructor
  · intro h
    obtain ⟨ra,rb⟩ := hs_args w h
    have rt := (hs_args w tt).1
    obtain ⟨r,ab⟩ := hs_total w true ra rb A.2 B.2
    obtain ⟨i,ai⟩ := hs_total w true ra rt A.2 T.2
    obtain ⟨j,bj⟩ := hs_total w true rt rb T.2 B.2
    obtain ⟨p,ij,_⟩ := am_total w (hs_axis w ai) j
    obtain ⟨d,pp⟩ := (an_group w).reversible.toProbeSum.total p p
    exact ⟨r,i,j,p,d,ab,ai,bj,ij,pp,
      (hs_balance_faces w (A := A) (B := B) tt zo ai bj ab ij pp).mp h⟩
  rintro ⟨_,_,_,_,_,ab,ai,bj,ij,pp,rs⟩
  exact (hs_balance_faces w tt zo ai bj ab ij pp).mpr rs

#print axioms hs_equal_self
#print axioms hs_leading
#print axioms hs_leading_product
#print axioms hs_balance_faces
#print axioms hs_axis_exact
#print axioms hs_companion
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
