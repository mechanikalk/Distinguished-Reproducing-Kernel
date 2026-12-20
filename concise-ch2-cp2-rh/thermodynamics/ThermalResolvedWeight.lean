import ThermalResolution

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

/-- The two endpoints can be read at different resolutions.
    The comparison of their upper readings measures exactly the
    quotient weight. No relation between the two scales is used. -/
theorem thermal_resolved_weight (w : rw_marked Q e o f M D P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e s)
    (eu : IntrinsicSum Q e u o) (sy : am_mul Q e o s Y u) (rb : am_mul Q e o r B u)
    (ra : am_mul Q e o r a e) (sb : am_mul Q e o s b a)
    (left : ShellRow Q e o K L x h p d c j)
    (right : ShellRow Q e o K L y H t E C J) (lt : ro_less Q e o h H)
    (ck : rc_count Q e o k) (nk : ¬ SameRow Q k o)
    (kh : am_mul Q e o k h i) (ci : rc_count Q e o i)
    (cl : rc_count Q e o l) (nl : ¬ SameRow Q l o)
    (lh : am_mul Q e o l H v) (cv : rc_count Q e o v) :
    (∃ g, ro_positive Q e o g ∧ ShellWeight Q e o K L Y B h d j H g ∧
      ∀ z, ShellWeight Q e o K L Y B h d j H z ↔ SameRow Q z g) ∧
    ∀ g, ShellWeight Q e o K L Y B h d j H g ↔
      ∃ A F G N, RefinedReading Q e o K L h i a b A F ∧
        RefinedReading Q e o K L H v a b G N ∧ IntrinsicSum Q A g G := by
  obtain ⟨_,A,F,_,low,single,_⟩ := thermal_raw_shell w kc lp two three eu sy rb left
  obtain ⟨_,G,N,_,high,only,_⟩ := thermal_raw_shell w kc lp two three eu sy rb right
  obtain ⟨ex,read⟩ := thermal_weight_iff w kc lp two three eu sy rb left right low high lt
  refine ⟨ex,?_⟩
  intro g
  refine (read g).trans ⟨fun ag => ⟨A,F,G,N,
    (thermal_refined_iff w kc lp two three eu sy rb ra sb left ck nk kh ci).mpr low,
    (thermal_refined_iff w kc lp two three eu sy rb ra sb right cl nl lh cv).mpr high,ag⟩,?_⟩
  rintro ⟨_,_,_,_,first,last,ag⟩
  have aa := (single _ _ (thermal_refined_sound w kc lp two three eu sy rb ra sb left first)).1
  have gg := (only _ _ (thermal_refined_sound w kc lp two three eu sy rb ra sb right last)).1
  exact (ag_rows w aa am_refl gg).mp ag

#print axioms thermal_resolved_weight
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
