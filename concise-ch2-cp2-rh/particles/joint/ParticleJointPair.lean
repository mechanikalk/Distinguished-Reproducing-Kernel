import ParticleJointRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The entire family of joint equations is independent of orientation. -/
theorem particle_joint_exchange (w : rw_marked Q e o f M D₀ P)
    (pair : (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) :
    ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F' := by
  intro F' j p
  have same : ∀ {C' D' : X → X → Prop}, Equivalent R' C' → Equivalent S' D' →
      (TraceGain Q e o R' S' F' p ↔ TraceGain Q e o C' D' F' p) := by
    intro C' D' rc sd
    exact ⟨fun g x y z a b c d xy xz => g x y z a b c d ((rc x y).mpr xy) ((sd x z).mpr xz),
      fun g x y z a b c d xy xz => g x y z a b c d ((rc x y).mp xy) ((sd x z).mp xz)⟩
  have trace : TraceGain Q e o R' S' F' p ↔ TraceGain Q e o U' V' F' p := by
    rcases pair with ⟨ru,sv⟩|⟨rv,su⟩
    · exact same ru sv
    exact (same rv su).trans (particle_trace_reverse w)
  exact ⟨fun h => ⟨h.1,trace.mp h.2⟩,fun h => ⟨h.1,trace.mpr h.2⟩⟩

/-- For the same live centered section, the first motion has just
    two possible graphs. Its reciprocal fixes the second graph. Swapping
    those two graphs preserves every combined order and trace test. -/
theorem particle_joint_pair (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (sh : SectionSpan Q e o (fun _ => True) K H') (zero : H' o o)
    (live : ∃ x z, H' x z ∧ ¬ SameRow Q z o)
    (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x) (keep : SectionMove R' H' H')
    (cu : TableAction K U') (dv : TableAction K V')
    (next : ∀ x y z, U' x y → V' x z → IntrinsicSum Q y z x) (hold : SectionMove U' H' H') :
    ((Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U')) ∧
    ∀ F' j p, JointMode Q e o K R' S' j p F' ↔ JointMode Q e o K U' V' j p F' := by
  obtain ⟨c,_,hc,_,_,_,_,_,_,vary⟩ := particle_factor_variable w kc lp two three four sh
  have co := particle_section_single w kc two three sh hc zero
  obtain ⟨x,z,hz,nz⟩ := live
  have test : SplitMotion Q K H' R' := ⟨ck,keep,S',dk,back⟩
  have other : SplitMotion Q K H' U' := ⟨cu,hold,V',dv,next⟩
  obtain ⟨A',B',_,_,_,inv,all⟩ :=
    (vary ⟨x,z,hz,fun zc => nz (am_trans zc co)⟩).2.2 ⟨R',test⟩
  have orient : ∀ {C' D' : X → X → Prop}, SplitMotion Q K H' C' →
      (∀ x y, C' x y ↔ D' y x) →
      (Equivalent C' A' ∧ Equivalent D' B') ∨ (Equivalent C' B' ∧ Equivalent D' A') := by
    intro C' D' split rev
    rcases all C' split with ca|cb
    · exact .inl ⟨ca,fun i j => (rev j i).symm.trans ((ca j i).trans (inv j i))⟩
    exact .inr ⟨cb,fun i j => (rev j i).symm.trans ((cb j i).trans (inv i j).symm)⟩
  have join : ∀ {C' D' E' : X → X → Prop}, Equivalent C' E' → Equivalent D' E' → Equivalent C' D' := by
    intro C' D' E' ce de i j
    exact (ce i j).trans (de i j).symm
  have pair : (Equivalent R' U' ∧ Equivalent S' V') ∨ (Equivalent R' V' ∧ Equivalent S' U') := by
    have first := orient test (particle_factor_inverse w kc lp ck dk back)
    have second := orient other (particle_factor_inverse w kc lp cu dv next)
    rcases first with ⟨ra,sb⟩|⟨rb,sa⟩
    · rcases second with ⟨ua,vb⟩|⟨ub,va⟩
      · exact .inl ⟨join ra ua,join sb vb⟩
      exact .inr ⟨join ra va,join sb ub⟩
    rcases second with ⟨ua,vb⟩|⟨ub,va⟩
    · exact .inr ⟨join rb vb,join sa ua⟩
    exact .inl ⟨join rb ub,join sa va⟩
  exact ⟨pair,particle_joint_exchange w pair⟩

#print axioms particle_joint_exchange
#print axioms particle_joint_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
