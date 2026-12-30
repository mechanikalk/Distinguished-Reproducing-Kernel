import AbcMassLaws

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f Y u m Z : X}

/-- Choose the least C with Y^m ≤ C^u. Since u ≤ m the cutoff
    satisfies Y ≤ C, and every W below C satisfies W^u < Y^m. -/
theorem abc_enlarge (w : rw_marked Q e o f M D P)
    (hY : rc_count Q e o Y) (hu : rc_count Q e o u) (nu : ¬ SameRow Q u o)
    (hm : rc_count Q e o m) (um : Within Q e o u m)
    (hZ : rc_count Q e o Z) (eZ : Smaller Q e o e Z) (ZY : Smaller Q e o Z Y) :
    ∃ C U V, rc_count Q e o C ∧ Smaller Q e o Z C ∧ Within Q e o Y C ∧
      rpow_at Q e o Y m U ∧ rpow_at Q e o C u V ∧ Within Q e o U V ∧
      ∀ W, rc_count Q e o W → Smaller Q e o W C →
        ∃ G, rpow_at Q e o W u G ∧ Smaller Q e o G U := by
  obtain ⟨g,hg,_,eg⟩ := eZ
  have eY := (abc_slot_split w hY (count_one w) hg eg ZY).1
  have nY := abc_digits_base_live w eY
  obtain ⟨A,yA,_⟩ := abc_power w hY nY hu
  obtain ⟨U,yU,hU,_⟩ := abc_power w hY nY hm
  have AU := (abc_index_order w hY eY yA yU).mp um
  have YU := within_trans w (abc_radix_bound w nu hY nY yA) AU
  have eU := (abc_order w hU (count_one w)).resolve_left
    (fun Ue => read_no_back w eY (within_trans w YU Ue))
  obtain ⟨C,hC,eC,b,x,V,hb,bC,bx,cV,xU,UV⟩ := abc_radix_exists w hu nu hU eU
  have YC := (abc_order w hY hC).resolve_right fun CY =>
    read_no_back w (abc_power_strict w hC (abc_digits_base_live w eC) hY nY CY nu cV yA)
      (within_trans w AU UV)
  have ZC := (abc_order w hC hZ).resolve_left
    (fun CZ => read_no_back w ZY (within_trans w YC CZ))
  refine ⟨C,U,V,hC,ZC,YC,yU,cV,UV,?_⟩
  intro W hW WC
  obtain ⟨G,_,wG,_⟩ := rpow_total w (cd_axis w hW) hu
  have Gx := abc_power_mono w hW hb (abc_radix_previous w bC WC) wG bx
  exact ⟨G,wG,(abc_order w hU (abc_power_count w hW wG)).resolve_left
    (fun UG => read_no_back w xU (within_trans w UG Gx))⟩

#print axioms abc_enlarge
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
