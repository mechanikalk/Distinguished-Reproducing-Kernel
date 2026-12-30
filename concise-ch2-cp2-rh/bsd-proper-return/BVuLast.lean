import BVuLayers
import BInLast
import BInThreshold

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}

/-- At a stopped index the contribution survives a full pass,
    including the vanishing of every later proper pass there. -/
theorem bvu_keep (w : rw_marked Q e o f M D P) (src : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (last : BInLast Q e o G m x) : BInLast Q e o (BODiv Q e o G) m x := by
  refine ⟨fun _ => bin_full w src hm nm last.1 (last.2 o G (bin_begin am_refl)),?_⟩
  intro i H path v hit
  have link : ∃ U, BInStack Q e o G i U ∧ BGeAdd Q e o U (BInPass Q e o U) H := by
    refine path (fun j R => ∃ U, BInStack Q e o G j U ∧ BGeAdd Q e o U (BInPass Q e o U) R)
      (fun _ jo => ⟨_,bin_begin jo,fun _ _ _ _ => bin_add w src⟩) ?_
    rintro _ _ _ ⟨U,old,add⟩ ij
    have data := (bin_layer w src old).2
    exact ⟨_,bin_more old ij,fun _ _ _ _ => bin_pass_add w data (bin_data w data) add⟩
  obtain ⟨U,old,add⟩ := link
  have data := (bin_layer w src old).2
  obtain ⟨a,ma⟩ := (bin_data w data).1 m hm nm
  obtain ⟨b,mb⟩ := (bin_data w (bin_data w data)).1 m hm nm
  obtain ⟨j,ij⟩ := (an_group w).reversible.toProbeSum.total i e
  have ab := bin_pass_add w data (bin_data w data) add hm nm ma mb hit
  exact am_trans (am_rev ((rc_add_zero w (last.2 j _ (bin_more old ij) b mb)).mp ab))
    (last.2 i U old a ma)

theorem bvu_last (w : rw_marked Q e o f M D P) (src : BOData Q e o G)
    (hm : rc_count Q e o m) (nm : ¬ SameRow Q m o)
    (last : BInLast Q e o G m x) (walk : BORepeat Q e o G j H) : BInLast Q e o H m x :=
  (walk (fun _ R => BOData Q e o R ∧ BInLast Q e o R m x)
    (fun _ _ => ⟨src,last⟩)
    (fun _ _ _ ih _ => ⟨bo_repeat_data w ih.1,bvu_keep w ih.1 hm nm ih.2⟩)).2

/-- The first live index remains fixed under every full pass. -/
theorem bvu_first (w : rw_marked Q e o f M D P) (hr : rc_count Q e o r)
    (nr : ¬ SameRow Q r o) (first : BInFirst Q e o G r) (walk : BORepeat Q e o G j H) :
    BInFirst Q e o H r :=
  walk (fun _ R => BInFirst Q e o R r) (fun _ _ => first)
    (fun _ _ _ old _ => ⟨fun _ _ _ _ lt => bin_before w old lt,
      fun _ => bin_at w old nr (cd_self w hr)⟩)

#print axioms bvu_keep
#print axioms bvu_last
#print axioms bvu_first
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
