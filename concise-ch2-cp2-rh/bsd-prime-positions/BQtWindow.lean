import BJtReturn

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


/-- One lower cutoff works for the entire signed cube. For each
    endpoint join the earlier window and the new corner's window.
    No distinctness of the abscissae is needed. -/
theorem bqt_window (w : rw_marked Q e o f M D P)
    (list : BCuList Q e o A B i S) :
    ∃ b, rc_count Q e o b ∧ ∀ l, rc_count Q e o l →
      BVOutside Q e o (fun p => ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
      Within Q e o b c → Within Q e o c l → ∀ a y, S a y → ¬ BVAt Q e o p y c ∧
        ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c) := by
  refine list (fun _ H => ∃ b, rc_count Q e o b ∧ ∀ l, rc_count Q e o l →
    BVOutside Q e o (fun p => ∀ c, rc_count Q e o c → ¬ SameRow Q c o →
    Within Q e o b c → Within Q e o c l → ∀ a y, H a y → ¬ BVAt Q e o p y c ∧
      ∀ z, IntrinsicSum Q y z o → ¬ BVAt Q e o p z c)) ?_ ?_
  · intro _ _
    exact ⟨o,rc_null am_refl,fun _ _ => bv_all w (fun _ _ _ _ _ _ _ _ _ no => no.elim)⟩
  rintro _ _ H x y ⟨b,hb,old⟩ _ pt _
  have start := ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).1
  have one := bv_insert (bv_empty am_refl) start pt (fun _ _ bad => False.elim bad)
  obtain ⟨d,hd,next⟩ := bsim_window w one
  obtain ⟨g,hg,both⟩ := bb_middle_after w hb hd
  refine ⟨g,hg,?_⟩
  intro l hl
  refine bv_map (bv_join w (old l hl) (next l hl)) ?_
  rintro p _ ⟨left,right⟩ c hc nc gc cl a v (prior|last)
  · exact left c hc nc (both c gc).1 cl a v prior
  exact right c hc nc (both c gc).2.1 cl a v (.inr last)

#print axioms bqt_window
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
