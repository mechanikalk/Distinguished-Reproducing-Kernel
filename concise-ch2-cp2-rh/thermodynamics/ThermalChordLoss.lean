import ThermalLastSecants

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

/-- Remove the rate denominator before comparing the two channels.
    With m+k=i and M_m+k z=M_i the average loss is
    q(M_m+i z). No external division or limit is used. -/
theorem thermal_chord_loss (w : rw_marked Q e o f M D P)
    (tm : rpow_at Q e o t m E) (ti : rpow_at Q e o t i H)
    (qe : am_mul Q e o q E R) (qh : am_mul Q e o q H e)
    (mk : IntrinsicSum Q m k i) (pk : ro_positive Q e o k)
    (ma : CountMean Q e o t m a) (ib : CountMean Q e o t i b)
    (kz : am_mul Q e o k z c) (ac : IntrinsicSum Q a c b)
    (kp : am_mul Q e o k x p) (rp : IntrinsicSum Q R p e)
    (iz : am_mul Q e o i z d) (ad : IntrinsicSum Q a d s) :
    am_mul Q e o q s x := by
  obtain ⟨E',A,me,mA,eA⟩ := ma
  obtain ⟨H',B,ih,iB,eB⟩ := ib
  have ea := (ag_rows w am_refl am_refl (rpow_congr w me tm am_refl am_refl)).mp eA
  have eb := (ag_rows w am_refl am_refl (rpow_congr w ih ti am_refl am_refl)).mp eB
  obtain ⟨u,ka,_⟩ := am_total w (ad_axis w kz) a
  obtain ⟨v,ia,_⟩ := am_total w (ad_axis w iz) a
  obtain ⟨l,ic,_⟩ := am_total w (ad_axis w iz) c
  obtain ⟨y,ks,_⟩ := am_total w (ad_axis w kz) s
  have au := ad_right w (an_group w) mk mA ka ia
  have vl := ag_distrib w ac ia ic iB
  have ul := ag_distrib w ad ka (raq_cross w iz kz ic) ks
  have ay := az_rotate w au ul vl
  have ey := thermal_regroup w ea ay eb
  obtain ⟨g,qy,_⟩ := am_total w (ad_axis w qe) y
  obtain ⟨j,qs,_⟩ := am_total w (ad_axis w qe) s
  have rg := ag_distrib w ey qe qy qh
  have jx := (am_cancel w pk.2 (raq_cross w qs ks qy) kp).mpr ((an_group w).cancel rg rp am_refl)
  exact am_move w qs am_refl am_refl jx

/-- Rescale the single correction at the original mode unit n.
    Multiplication by q, i and n is shared by both gaps. -/
theorem thermal_chord_restore (w : rw_marked Q e o f M D P)
    (tm : rpow_at Q e o t m E) (ti : rpow_at Q e o t i H)
    (qe : am_mul Q e o q E R) (qh : am_mul Q e o q H e)
    (mk : IntrinsicSum Q m k i) (pk : ro_positive Q e o k)
    (ma : CountMean Q e o t m a) (ib : CountMean Q e o t i b)
    (kz : am_mul Q e o k z c) (ac : IntrinsicSum Q a c b)
    (kp : am_mul Q e o k x p) (rp : IntrinsicSum Q R p e)
    (na : am_mul Q e o n a A) (nx : am_mul Q e o n x B)
    (qa : am_mul Q e o q A C) (qi : am_mul Q e o q i j)
    (nj : am_mul Q e o n j l) (lz : am_mul Q e o l z g) :
    IntrinsicSum Q C g B := by
  obtain ⟨d,iz,_⟩ := am_total w (am_star_axis w (rc_self w (rpow_count ti))) z
  obtain ⟨s,ad⟩ := (an_group w).reversible.toProbeSum.total a d
  have qs := thermal_chord_loss w tm ti qe qh mk pk ma ib kz ac kp rp iz ad
  obtain ⟨u,qu,_⟩ := am_total w (ad_axis w qa) a
  obtain ⟨v,qv,_⟩ := am_total w (ad_axis w qa) d
  obtain ⟨y,nv,_⟩ := am_total w (ad_axis w na) v
  have jz := am_compose w qi iz qv
  have yg := am_congr w (am_compose w nj jz nv) lz am_refl am_refl
  exact ag_distrib w (ag_distrib w ad qu qv qs) (raq_cross w qu na qa)
    (am_move w nv am_refl am_refl yg) nx

#print axioms thermal_chord_loss
#print axioms thermal_chord_restore
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
