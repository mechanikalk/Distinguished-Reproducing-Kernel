import AbcFoldReading
import AbcFoldAttach

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}

variable {H A U V : X}

/-- Root data for a test using just powers and their residues. -/
def AbcFoldSource (Q : X → X → Prop) (e o H d u g v n x z : X) : Prop :=
  rc_count Q e o u ∧ rc_count Q e o g ∧ (¬ SameRow Q u o) ∧ (¬ SameRow Q g o) ∧
    CountCoprime Q e o u g ∧ IntrinsicSum Q u g v ∧
    (∃ i, am_mul Q e o u g i ∧ am_mul Q e o i v n) ∧
    rpow_at Q e o u d x ∧ rpow_at Q e o v d z ∧
    ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e

theorem abc_fold_present (w : rw_marked Q e o f M D P)
    (hd : CountPrime Q e o d) (dd : am_mul Q e o d d H)
    (src : AbcFoldSource Q e o H d u g v n x z) (ra : AbcFoldRough Q e o H n a) :
    ∃ U, AbcFoldReading Q e o u v n x z U ∧
      (∀ V, AbcFoldReading Q e o u v n x z V → SameRow Q U V) ∧
      (∀ i, rc_count Q e o i → CountDvd Q e o i U → CongruentCount Q e o d i e) ∧
      ∃ X' Y Z m t, AbcFoldTrial Q e o H d X' Y Z m t ∧ SameRow Q z Z ∧
        AbcFoldRecord Q e o H d X' Y Z m t v a U := by
  obtain ⟨hu,hg,nu,ng,cop,ug,⟨i,ui,iv⟩,ux,vz,both⟩ := src
  have hv := count_add w hu hg ug
  have hn := count_mul w (count_mul w hu hg ui) hv iv
  have nn := aq_live w iv (aq_live w ui nu ng) (abc_add_live w hu hg nu ug)
  obtain ⟨r,rad⟩ := abc_radical_exists w hn nn
  have base : AbcPoint Q e o u g v n r := ⟨hu,hg,nu,ng,cop,ug,⟨i,ui,iv⟩,rad⟩
  have all : ∀ i, rc_count Q e o i → (¬ SameRow Q i o) → Within Q e o i H →
      CongruentCount Q e o i u e ∧ CongruentCount Q e o i v e ∧ CountDvd Q e o i g := by
    intro j hj nj low
    obtain ⟨ue,ve⟩ := both j hj nj low
    exact ⟨ue,ve,residue_gap_dvd w hj hg ug (residue_trans w hj ue (residue_symm ve))⟩
  obtain ⟨X',Y,Z,m,t,s,q,E,b,U,trial,out,uX,vZ,hE,nE,dE,gq,unit,fresh,rb,ab,hU,bU⟩ :=
    abc_fold_attach w base hd.1 hd.2.1 dd all ra
  obtain ⟨reading,div⟩ :=
    abc_fold_reading w base out hd dd uX vZ all hE nE dE gq unit fresh rb hU bU
  have zZ := rpow_unique w vz vZ
  have read : AbcFoldReading Q e o u v n x z U := by
    refine ⟨reading.1,reading.2.1,?_⟩
    intro p j A B l C G hp nj pj pA hl lp ul vl
    have test := reading.2.2 p j A B l C G hp nj pj pA hl lp ul vl
    have xX := residue_of_row w hp.1 hp.2.1 (abc_power_count w hu ux) (rpow_unique w ux uX)
    have diff := residue_of_row w hp.1 hp.2.1 (abc_power_count w hv vz) zZ
    constructor
    · intro hit
      obtain ⟨miss,XZ,CG⟩ := test.mp hit
      exact ⟨miss,residue_trans w hp.1 xX (residue_trans w hp.1 XZ (residue_symm diff)),CG⟩
    rintro ⟨miss,xz,CG⟩
    exact test.mpr ⟨miss,residue_trans w hp.1 (residue_symm xX) (residue_trans w hp.1 xz diff),CG⟩
  exact ⟨U,read,fun _ => abc_fold_reading_unique w hu hv read,
    fun j hj jU => div j hj (cd_trans w jU ⟨b,rb.1,aq_comm w bU (cd_axis w hU)⟩),
    X',Y,Z,m,t,trial,zZ,u,g,n,r,s,q,E,b,base,out,uX,vZ,all,hE,nE,dE,gq,unit,fresh,ra,rb,ab,hU,bU⟩

#print axioms AbcFoldSource
#print axioms abc_fold_present
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
