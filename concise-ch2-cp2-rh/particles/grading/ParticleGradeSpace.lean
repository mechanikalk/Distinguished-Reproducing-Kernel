import ParticleGradeValue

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

/-- An actual output proportional to the input on the whole
    table. Neither a scaling order nor a phase is prescribed. -/
def OperatorGain (Q : X → X → Prop) (e o : X)
    (𝓣 : (X → X → Prop) → (X → X → Prop) → Prop) (b : X) (F' : X → X → Prop) : Prop :=
  ∃ G', 𝓣 F' G' ∧ ∀ x y z, F' x y → G' x z → am_mul Q e o b y z

/-- A fixed operator reading defines a shared subspace, including
    the kernel of the operator for the blank reading. -/
theorem particle_multiplier_space (w : rw_marked Q e o f M D₀ P)
    (op : SharedOperator Q e o K L 𝓣) (b : X) :
    SharedSpace Q e o K L (OperatorGain Q e o 𝓣 b) := by
  obtain ⟨_,source,_,eq,mul,add,move⟩ := op
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · rintro F' ⟨G',fg,_⟩
    exact (source _ _ fg).1
  · rintro a F' ra ⟨G',fg,gain⟩
    refine ⟨_,mul a F' G' ra fg,?_⟩
    rintro x y z ⟨v,fv,av⟩ ⟨u,gu,au⟩
    exact raq_cross w av (gain _ _ _ fv gu) au
  · rintro F' H' ⟨G',fg,first⟩ ⟨J',hj,second⟩
    refine ⟨_,add _ _ _ _ fg hj,?_⟩
    rintro x y z ⟨v,u,fv,hu,vu⟩ ⟨p,q,gp,jq,pq⟩
    exact particle_merge w vu (first _ _ _ fv gp) (second _ _ _ hu jq) pq
  · rintro F' H' ⟨G',fg,gain⟩ same
    have refl : Equivalent G' G' := fun _ _ => Iff.rfl
    exact ⟨G',eq _ _ _ _ fg same refl,fun x y z hy gz => gain x y z ((same x y).mpr hy) gz⟩
  rintro R' F' H' kr lr ⟨G',fg,gain⟩ fh
  obtain ⟨J',_,gj⟩ := section_image (B:=fun _ => True) kr (fun _ => Iff.rfl) (source _ _ fg).2
  refine ⟨J',move _ _ _ _ _ kr lr fg fh gj,?_⟩
  intro x y z hy jz
  obtain ⟨v,vx⟩ := kr.onto x
  exact gain v y z ((fh vx y).mpr hy) ((gj vx z).mpr jz)

/-- Test the operator on one live homogeneous member. The measured
    gain must agree with the affine value at that order. -/
theorem particle_multiplier_at (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (unit : SameRow Q I e) (steps : IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W)
    (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (power : SectionPower Q e o F' j) (fy : F' x y) (ny : ¬ SameRow Q y o)
    (gain : OperatorGain Q e o 𝓣 b F') :
    ∃ a, am_mul Q e o d j a ∧ IntrinsicSum Q e a b := by
  obtain ⟨G',fg,probe⟩ := gain
  have graph := (weights _ _).mp fg
  obtain ⟨z,gz⟩ := (particle_span w kc two three graph.2.1 x).1
  obtain ⟨a,dj,_⟩ := am_total w (az_diff_axis w ri rj steps.1) j
  obtain ⟨u,ea⟩ := (an_group w).reversible.toProbeSum.total e a
  have uy := particle_grade_value w kc lp two three ri rj rn rw unit steps graph power fy gz dj ea
  have ub := particle_action_cancel w ny uy (probe x y z fy gz)
  exact ⟨a,dj,(ag_rows w am_refl am_refl ub).mp ea⟩

/-- A nonblank common step makes each attained eigenspace
    exactly one family. No chosen basis of the section is used. -/
theorem particle_multiplier_grade (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (ri : Aligned Q e I) (rj : Aligned Q e J) (rn : Aligned Q e N) (rw : Aligned Q e W)
    (unit : SameRow Q I e) (steps : IntrinsicSum Q I d J ∧ IntrinsicSum Q J d N ∧ IntrinsicSum Q N d W)
    (nd : ¬ SameRow Q d o)
    (op : SharedOperator Q e o K L 𝓣) (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (order : SectionOrder Q e o K j) (dj : am_mul Q e o d j a) (ea : IntrinsicSum Q e a b) :
    ∀ F', OperatorGain Q e o 𝓣 b F' ↔ PowerSpace Q e o K j F' := by
  have witness : ∃ G', PowerSpace Q e o K j G' := by
    obtain ⟨G',gg,_,pg⟩ := order
    exact ⟨G',gg,pg⟩
  have test := particle_sector_inclusion w kc lp two three four
    (particle_multiplier_space w op b) (particle_power_space w kc lp j) witness
  have sub : ∀ F', OperatorGain Q e o 𝓣 b F' → PowerSpace Q e o K j F' := by
    apply test.mpr
    intro 𝒜 atom inside G' member
    obtain ⟨n,ord,same⟩ := (particle_atoms w kc lp two three four).mp atom
    obtain ⟨H',x,z,mem,hit,nz⟩ := atom.2.1
    obtain ⟨v,dn,ev⟩ := particle_multiplier_at w kc lp two three ri rj rn rw unit steps weights
      ((same _).mp mem).2 hit nz (inside H' mem)
    have nj := (am_cancel w nd dn dj).mpr ((an_group w).cancel ev ea am_refl)
    exact ((particle_sector_equal w kc two three ord).mpr nj G').mp ((same G').mp member)
  intro F'
  refine ⟨sub F',?_⟩
  rintro ⟨sec,power⟩
  obtain ⟨G',fg⟩ := op.1 _ sec
  exact ⟨G',fg,fun _ _ _ fy gz => particle_grade_value w kc lp two three ri rj rn rw unit steps
    ((weights _ _).mp fg) power fy gz dj ea⟩

#print axioms OperatorGain
#print axioms particle_multiplier_space
#print axioms particle_multiplier_at
#print axioms particle_multiplier_grade
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
