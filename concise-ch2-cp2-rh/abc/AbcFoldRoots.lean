import AbcFoldTrial

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f d x y z m t : X}

/-- The strict ordering of the powers forces a positive gap between
    their roots. That gap divides the trial gap, and every positive
    modulus through H already divides the gap between the roots. -/
theorem abc_fold_roots (w : rw_marked Q e o f M D P) {H : X}
    (trial : AbcFoldTrial Q e o H d x y z m t) (nd : ¬ SameRow Q d o) :
    ∃ u g v n r q, AbcPoint Q e o u g v n r ∧ rpow_at Q e o u d x ∧
      rpow_at Q e o v d z ∧ rc_count Q e o q ∧ (¬ SameRow Q q o) ∧
      am_mul Q e o g q y ∧ ∀ i, rc_count Q e o i → (¬ SameRow Q i o) →
        Within Q e o i H → CongruentCount Q e o i u e ∧
          CongruentCount Q e o i v e ∧ CountDvd Q e o i g := by
  obtain ⟨hx,hy,nx,ny,cop,xy,_,pair,_⟩ := trial
  obtain ⟨u,v,hu,hv,ux,vz,small⟩ := pair
  obtain ⟨g,hg,ng,ug⟩ := (abc_order w hv hu).resolve_left fun vu =>
    read_no_back w ⟨y,hy,ny,xy⟩ (abc_power_mono w hv hu vu vz ux)
  have du := abc_fold_divides w hu nd ux
  have dv := abc_fold_divides w hv nd vz
  have nu : ¬ SameRow Q u o := by
    obtain ⟨_,_,ua⟩ := du
    exact fun uo => nx ((am_zero w ua).mpr (.inl uo))
  have xz := (abc_support_coprime w hx hy xy cop).1
  have roots : CountCoprime Q e o u g := fun p hp pu pg =>
    xz p hp (cd_trans w pu du) (cd_trans w (cd_add w pu pg ug) dv)
  obtain ⟨a,ha,prod⟩ := cd_mul w hu hg
  obtain ⟨n,hn,av⟩ := cd_mul w ha hv
  have nn := aq_live w av (aq_live w prod nu ng) (abc_add_live w hu hg nu ug)
  obtain ⟨r,rad⟩ := abc_radical_exists w hn nn
  have point : AbcPoint Q e o u g v n r := ⟨hu,hg,nu,ng,roots,ug,⟨a,prod,av⟩,rad⟩
  have uv := residue_add_multiple w hu hg ng (count_one w) (am_one_right w (cd_axis w hg)) ug
  obtain ⟨q,hq,gq⟩ := residue_gap_dvd w hg hy xy (abc_fold_modpow w hg ng uv ux vz)
  refine ⟨u,g,v,n,r,q,point,ux,vz,hq,fun qo => ny ((am_zero w gq).mpr (.inr qo)),gq,?_⟩
  intro i hi ni iH
  obtain ⟨ue,ve⟩ := small i hi ni iH
  exact ⟨ue,ve,residue_gap_dvd w hi hg ug (residue_trans w hi ue (residue_symm ve))⟩

#print axioms abc_fold_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
