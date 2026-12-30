import ThermalCoupledComplement
import ThermalCoupledEnergy
import ThermalCoupledProducts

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

/-- For reciprocal first radii every coupled measurement gives
    the same rows, including both individual ratios
    and both combined energies. No equality of point names is used. -/
theorem thermal_coupled_unique (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (four : am_mul Q e o r r c) (nine : am_mul Q e o s s d)
    (mp : am_mul Q e o m p e) (pair : CoupledModes Q e o K L r s m p T S F G a b A N U V) :
    ∀ T' S' F' G' a' b' A' N' U' V',
      CoupledModes Q e o K L r s m p T' S' F' G' a' b' A' N' U' V' →
      SameRow Q T T' ∧ SameRow Q S S' ∧ SameRow Q F F' ∧ SameRow Q G G' ∧
      SameRow Q a a' ∧ SameRow Q b b' ∧ SameRow Q A A' ∧ SameRow Q N N' ∧
      SameRow Q U U' ∧ SameRow Q V V' := by
  intro T' S' F' G' a' b' A' N' U' V' other
  obtain ⟨⟨_,_,tt,ss,tu⟩,fixed⟩ := thermal_coupled_complement w two mp pair
  obtain ⟨⟨_,_,tt',ss',tu'⟩,_⟩ := thermal_coupled_complement w two mp other
  obtain ⟨t',s'⟩ := fixed _ _ _ _ _ _ _ _ _ _ other
  obtain ⟨ma,ab,ra,fg,pf,pg,_,_,_,⟨_,_,rb,sx,cg⟩,_,_,_,_,_,fi,gj,ci,sh,dj⟩ :=
    thermal_coupled_products w two three four nine mp tt ss tu pair
  obtain ⟨ma',ab',ra',fg',_,_,_,_,_,⟨_,_,rb',sx',cg'⟩,_,_,_,_,_,fi',gj',ci',sh',dj'⟩ :=
    thermal_coupled_products w two three four nine mp tt' ss' tu' other
  have pr := ro_rise w (ro_unit w).1 (ro_unit w) two
  have ps := ro_rise w pr.1 (ro_unit w) three
  have pc := ro_times w pr pr four
  have pd := ro_times w ps ps nine
  have aa := (an_group w).single ma ma'
  have ff := (an_group w).single ((ag_rows w am_refl aa am_refl).mp ra) ra'
  have ii := (am_cancel w pf.2 fi (am_move w fi' (am_rev ff) am_refl am_refl)).mpr am_refl
  have hh := am_congr w ci ci' am_refl ii
  have vv := (an_group w).single ((ag_rows w am_refl hh am_refl).mp sh) sh'
  have jj := (am_cancel w pd.2 dj dj').mpr vv
  have gg := (am_cancel w (inverse_positive w pg gj).2 (am_reverse w gj)
    (am_move w (am_reverse w gj') (am_rev jj) am_refl am_refl)).mpr am_refl
  have xx := (am_cancel w ps.2 sx sx').mpr (am_congr w cg cg' am_refl gg)
  have bb := (an_group w).cancel rb rb' xx
  have AA := (an_group w).single ((ag_rows w aa bb am_refl).mp ab) ab'
  obtain ⟨shift,_,_,rA,sum,cv⟩ := thermal_coupled_energy w two three four tt ss tu pair
  obtain ⟨shift',_,_,rA',sum',cv'⟩ := thermal_coupled_energy w two three four tt' ss' tu' other
  have same := am_congr w rA rA' am_refl AA
  have VV := (am_cancel w pc.2 cv cv').mpr
    ((an_group w).single ((ag_rows w same bb am_refl).mp sum) sum')
  exact ⟨t',s',ff,gg,aa,bb,AA,am_congr w fg fg' ff gg,
    (an_group w).cancel shift shift' VV,VV⟩

#print axioms thermal_coupled_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
