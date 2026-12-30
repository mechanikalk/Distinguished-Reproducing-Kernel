import ThermalPrecision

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

/-- Read a change from the two radius sums A,B, products G,H and
    second squared radii q,j. Four times the energy at either end
    is twice the sum plus the second reading. The entropy increment
    uses the quotient of the products. This test has no temperature. -/
def RawChord (Q : X → X → Prop) (e o r c q A G j B H J l u : X) : Prop :=
  ∃ d Y a b h k t, IntrinsicSum Q B d A ∧ am_mul Q e o Y H G ∧
    am_mul Q e o r A a ∧ am_mul Q e o r B b ∧
    IntrinsicSum Q a q h ∧ IntrinsicSum Q b j k ∧ am_mul Q e o c J t ∧
    IntrinsicSum Q k t h ∧ EntropyBand Q e o d Y l u

/-- A change of representatives of the measured displacement and
    factor preserves the whole interval, even after subdivision. -/
theorem thermal_entropy_move (w : rw_marked Q e o f M D P)
    (band : EntropyBand Q e o A G l u) (ab : SameRow Q A B) (gh : SameRow Q G H) :
    EntropyBand Q e o B H l u := by
  obtain ⟨x,y,raw,ax,ay⟩ := band
  refine ⟨x,y,?_,(ag_rows w ab am_refl am_refl).mp ax,(ag_rows w ab am_refl am_refl).mp ay⟩
  refine thermal_band_induct raw (fun g i j => ∀ h, SameRow Q g h → RadialBand Q e o h i j)
    ?_ ?_ H gh
  · intro g p q i j cell ip qj h same
    obtain ⟨eq,nq,t,gt,pt⟩ := (thermal_cell_iff w).mp cell
    exact thermal_band_base ((thermal_cell_iff w).mpr
      ⟨(ag_rows w am_refl am_refl same).mp eq,nq,t,am_move w gt same am_refl am_refl,pt⟩) ip qj
  intro g k m a b i j d t first _ other _ prod ai bj h same
  exact thermal_band_join first other (am_move w prod am_refl am_refl same) ai bj

/-- Two reports on the same input have the same energy change and
    overlapping entropy intervals, also for different representatives
    of the quotient or the energy readings. -/
theorem thermal_chord_overlap (w : rw_marked Q e o f M D P)
    (pc : ro_positive Q e o c) (ph : ro_positive Q e o H)
    (first : RawChord Q e o r c q A G j B H J l u)
    (last : RawChord Q e o r c q A G j B H I x y) :
    SameRow Q J I ∧ RadialLe Q e o l y ∧ RadialLe Q e o x u := by
  obtain ⟨_,_,_,_,_,_,_,bd,yh,ra,rb,aq,bj,cj,kt,one⟩ := first
  obtain ⟨_,_,_,_,_,_,_,be,zh,ra',rb',aq',bj',ci,kt',other⟩ := last
  have aa := am_congr w ra ra' am_refl am_refl
  have bb := am_congr w rb rb' am_refl am_refl
  have hh := (an_group w).single ((ag_rows w aa am_refl am_refl).mp aq) aq'
  have kk := (an_group w).single ((ag_rows w bb am_refl am_refl).mp bj) bj'
  have ji := (am_cancel w pc.2 cj ci).mpr
    ((an_group w).cancel ((ag_rows w kk am_refl hh).mp kt) kt' am_refl)
  have rh := am_star_axis w (ro_self w ph.1)
  have yz := (am_cancel w ph.2 (aq_comm w yh rh) (aq_comm w zh rh)).mpr am_refl
  have same := thermal_entropy_move w one ((an_group w).cancel bd be am_refl) yz
  exact ⟨ji,thermal_entropy_overlap w same other,thermal_entropy_overlap w other same⟩

#print axioms RawChord
#print axioms thermal_entropy_move
#print axioms thermal_chord_overlap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
