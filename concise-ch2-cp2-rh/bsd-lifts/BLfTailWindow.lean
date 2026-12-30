import BLfTailScale

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f : X} {G : X → X → Prop}

/-- One cutoff works for the change of the first scan and the
    deviation of the second scan from its initial slope. Both are
    read on the very same interval ending at q. -/
theorem blf_tail_window (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (shift : BWnShift Q e o G) :
    ∀ m, rc_count Q e o m → ¬ SameRow Q m o →
      ∃ b, rc_count Q e o b ∧ ∀ z l q d t x y h u X₁ Y₁ U V i j,
        rc_count Q e o z → rc_count Q e o l → Within Q e o b l →
        IntrinsicSum Q z l q → am_mul Q e o l l d → Within Q e o d q →
        am_mul Q e o q q t → BOScan Q e o G o z x → BOTotal Q e o G z y →
        am_mul Q e o l x h → IntrinsicSum Q y h u →
        BOScan Q e o G o q X₁ → BOTotal Q e o G q Y₁ →
        IntrinsicSum Q x U X₁ → IntrinsicSum Q u V Y₁ →
        am_mul Q e o m U i → am_mul Q e o m V j →
        Box Q e o i t ∧ Box Q e o j t := by
  intro m hm nm
  obtain ⟨c,hc,first⟩ := shift m hm nm
  obtain ⟨a,ha,second⟩ := bwn_chord w data shift m hm nm
  obtain ⟨b,ca⟩ := (an_group w).reversible.toProbeSum.total c a
  refine ⟨b,count_add w hc ha ca,?_⟩
  intro z l q d t x y h u X₁ Y₁ U V i j hz hl bl zl ll dq qq left base lx yh
    right total xU uV mU mV
  have cl := within_trans w ⟨a,ha,ca⟩ bl
  have al := within_trans w ⟨c,hc,an_swap w ca⟩ bl
  have hq := count_add w hz hl zl
  obtain ⟨r,hr,lq⟩ := cd_mul w hl hq
  obtain ⟨s,_,rl⟩ := cd_mul w hr hl
  have ql := aq_comm w lq (cd_axis w hq)
  exact ⟨be_extent w (be_mono w hq ⟨z,hz,an_swap w zl⟩ ql qq)
    (first z l q l q x X₁ U i r hz hl cl zl hl (bo_inside w) zl left right xU mU lq),
    be_extent w (be_mono w hq dq (bhc_assoc w ql ll rl) qq)
    (second z l q l q x y Y₁ h u V j r s hz hl al zl hl (bo_inside w) zl left base
      total lx yh uV mV lq rl)⟩

#print axioms blf_tail_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
