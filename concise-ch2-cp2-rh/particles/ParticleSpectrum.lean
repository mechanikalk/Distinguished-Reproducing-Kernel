import ParticleComponents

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

/-- No separately chosen columns are necessary to realize all
    four orders. At the unit input, the single column labelled
    by the unit has four nonblank components. -/
theorem particle_reference (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      SectionPower Q e o A' o ∧ SectionPower Q e o B' e ∧
      SectionPower Q e o C' r ∧ SectionPower Q e o D' t ∧
      A' e e ∧ B' e t ∧ C' e t ∧ D' e e ∧
      ∀ x a b c d, RayLaw Q e o (fun u z => K u e z) x a b c d →
        A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨i,hi⟩ := turn_exists w
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,take,_⟩ :=
    particle_components w kc two three (particle_column Q e o K e) hi
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have law := particle_column_law w kc two three (ap_scalar w am_unit)
    am_one_left am_one_left (am_one_right w rt) (am_one_right w rt)
  obtain ⟨ax,bx,cx,dx⟩ := take e e t t e law
  exact ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,ax,bx,cx,dx,take⟩

theorem particle_order_at (w : rw_marked Q e o f M D₀ P) (sec : SectionSpan Q e o (fun _ => True) K F')
    (power : SectionPower Q e o F' j) (hit : F' e z) (nz : ¬ SameRow Q z o)
    (mj : SameRow Q m j) :
    SectionOrder Q e o K m := by
  refine ⟨F',sec,⟨e,z,hit,nz⟩,?_⟩
  intro s x y b sx fb
  obtain ⟨u,v,pow,ub,fv⟩ := power s x y b sx fb
  exact ⟨u,v,rpow_move w pow am_refl (am_rev mj) am_refl,ub,fv⟩

/-- Necessity and sufficiency for an arbitrary proposed count,
    expressed as row agreement with the recovered orders. -/
theorem particle_spectrum (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) :
    SectionOrder Q e o K j ↔ SameRow Q j o ∨ SameRow Q j e ∨ SameRow Q j r ∨ SameRow Q j t := by
  refine ⟨particle_cutoff w kc two three,?_⟩
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,ax,bx,cx,dx,_⟩ :=
    particle_reference w kc two three
  have nt := roc_live w (rc_succ (count_one w) two) three
  rintro (j0|j1|j2|j3)
  · exact particle_order_at w aa pa ax (am_one_live w) j0
  · exact particle_order_at w bb pb bx nt j1
  · exact particle_order_at w cc pc cx nt j2
  exact particle_order_at w dd pd dx (am_one_live w) j3

#print axioms particle_reference
#print axioms particle_order_at
#print axioms particle_spectrum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
