import ReturnShiftChange
import ReturnShiftReverse



set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L A B : X → X → X → Prop}


theorem sh_reverse_profile (du : Partners K L e f o) (h : K x y t) (w : X) :
    Links L t w ↔ sh_probe L x y w := by
  have r := datum_returns_at du.1
  constructor
  · intro hit
    obtain ⟨a,b,ay,bx,at',bt⟩ := sh_old_both du h hit
    exact ⟨⟨a,t,sh_back_of du ay,at',hit⟩,b,t,sh_back_of du bx,bt,hit⟩
  rintro ⟨⟨a,d,ha,ad,dw⟩,b,u,_,bu,uw⟩
  rcases ca_origin r x with eq|nx
  · subst x
    have row : ConstantRow L o e := (sh_const du).mpr ⟨rfl,rfl⟩
    obtain ⟨p,anc,ab,_⟩ := geometry r
    obtain ⟨_,_,_,only⟩ := dual_value p anc ab false o b
    have ue := (only u ((sd_pair_dual du o b u).mp bu)).trans
      (only e ((sd_pair_dual du o b e).mp (row b))).symm
    have et := datum_functional r.datum _ _ _ _ (r.1.1 y) h
    exact (ue.trans et) ▸ uw
  have old := (sh_cell du ((sh_back du nx).mp ha)).mpr ad
  exact (datum_functional r.datum _ _ _ _ old h) ▸ dw

theorem sh_reverse (du : Partners K L e f o) : Agree (sh_table L) K := by
  intro x y z
  constructor
  · rintro ⟨⟨a,b,c⟩,test⟩
    obtain ⟨t,cell⟩ := Escape.table_value (datum_returns_at du.1) x y
    have row : SameRow (Links L) z t := fun w => (test w).trans (sh_reverse_profile du cell w).symm
    exact (sh_old_same du c cell row).symm ▸ cell
  intro cell
  obtain ⟨b,out⟩ := nx_negative du cell
  exact ⟨⟨b,e,out⟩,sh_reverse_profile du cell⟩

theorem sh_involution (r : ReturnsAt K e f o) :
    Agree (sh_table (sh_table K)) K ∧ ¬ Agree K (sh_table K) :=
  ⟨sh_reverse (sh_partner r),(sh_partner r).separate⟩

#print axioms sh_reverse_profile
#print axioms sh_reverse
#print axioms sh_involution
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
