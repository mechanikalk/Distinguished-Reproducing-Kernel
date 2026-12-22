import ParticleFamily
import ParticleBlocks
import ParticleLabelSlices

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

/-- Every slot of a row is represented simultaneously by a
    section. Blank padding is allowed and carries no free scalar. -/
def FrameBasis (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (R : X → X → X → X → X → Prop) : Prop :=
  ∃ F' G' H' I', SectionSpan Q e o (fun _ => True) K F' ∧ SectionSpan Q e o (fun _ => True) K G' ∧
    SectionSpan Q e o (fun _ => True) K H' ∧ SectionSpan Q e o (fun _ => True) K I' ∧
    ∀ x a b c d, R x a b c d → F' x a ∧ G' x b ∧ H' x c ∧ I' x d

/-- Varying the column, including the quarter-turn columns, isolates
    both first-order readings. -/
theorem particle_first_basis (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) :
    FrameBasis Q e o K (BlockOne Q e o f) := by
  apply particle_family w hi
  intro s rs
  obtain ⟨F',_,_,ff,_,_,take⟩ := particle_label_slices w kc two three hi ht rs
  refine ⟨F',ff,?_⟩
  rintro x a b c d ⟨point,co,do'⟩
  obtain ⟨_,B,_,_,E,F,_,terms⟩ := particle_plane_terms w point.1 point.2.1
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  obtain ⟨_,rB,_⟩ := am_total w rr B
  obtain ⟨_,tE,_⟩ := am_total w rt E
  obtain ⟨_,tF,_⟩ := am_total w rt F
  obtain ⟨_,_,_,fz,_,_,read,_⟩ := take _ _ _ _ _ _ _ _ _ _ _ _ _ point terms rB tE tF
  exact ⟨_,fz,particle_ray_rows w read ⟨am_refl,am_refl,am_rev co,am_rev do'⟩⟩

/-- The mixed square occurs twice. Remove that exact multiplicity
    using the inverse of the recovered second count. -/
theorem particle_second_basis (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) :
    FrameBasis Q e o K (BlockTwo Q e o f) := by
  let R := fun (x a j c d : X) => ∃ b, BlockTwo Q e o f x a b c d ∧ am_mul Q e o r b j
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  have marked : FrameBasis Q e o K R := by
    apply particle_family w hi
    intro s rs
    obtain ⟨_,G',_,_,gg,_,take⟩ := particle_label_slices w kc two three hi ht rs
    refine ⟨G',gg,?_⟩
    rintro x A I C d ⟨B,⟨_,_,_,E,F,_,point,terms,do'⟩,rB⟩
    obtain ⟨_,tE,_⟩ := am_total w rt E
    obtain ⟨_,tF,_⟩ := am_total w rt F
    obtain ⟨_,_,_,_,gz,_,_,read,_⟩ := take _ _ _ _ _ _ _ _ _ _ _ _ _ point terms rB tE tF
    exact ⟨_,gz,particle_ray_rows w read ⟨am_refl,am_refl,am_refl,am_rev do'⟩⟩
  obtain ⟨F',G',H',I',ff,gg,hh,ii,take⟩ := marked
  obtain ⟨p,rp,_,_,_,pr,_⟩ := am_inverse w rr (ri_two_live w two)
  refine ⟨F',SectionScale Q e o p G',H',I',ff,
    fun _ col mul add eq => mul _ _ rp (gg _ col mul add eq),hh,ii,?_⟩
  intro x a b c d row
  obtain ⟨j,rb,_⟩ := am_total w rr b
  obtain ⟨fx,gx,hx,ix⟩ := take x a j c d ⟨b,row,rb⟩
  exact ⟨fx,⟨j,gx,particle_reassociate w pr rb am_one_left⟩,hx,ix⟩

/-- Both inner cubic entries have exactly the same factor. -/
theorem particle_third_basis (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (hi : Turn Q e o i) (ht : am_mul Q e o h t e) :
    FrameBasis Q e o K (BlockThree Q e o f) := by
  let R := fun (x a j k d : X) => ∃ b c, BlockThree Q e o f x a b c d ∧
    am_mul Q e o t b j ∧ am_mul Q e o t c k
  have rr := an_sum_axis w am_unit am_unit two
  have rt := an_sum_axis w rr am_unit three
  have marked : FrameBasis Q e o K R := by
    apply particle_family w hi
    intro s rs
    obtain ⟨_,_,H',_,_,hh,take⟩ := particle_label_slices w kc two three hi ht rs
    refine ⟨H',hh,?_⟩
    rintro x D J N G ⟨E,F,⟨_,_,_,B,_,point,terms⟩,tE,tF⟩
    obtain ⟨_,rB,_⟩ := am_total w rr B
    obtain ⟨_,_,_,_,_,hz,_,_,read⟩ := take _ _ _ _ _ _ _ _ _ _ _ _ _ point terms rB tE tF
    exact ⟨_,hz,read⟩
  obtain ⟨F',G',H',I',ff,gg,hh,ii,take⟩ := marked
  have rh := ad_axis w ht
  refine ⟨F',SectionScale Q e o h G',SectionScale Q e o h H',I',ff,
    fun _ col mul add eq => mul _ _ rh (gg _ col mul add eq),
    fun _ col mul add eq => mul _ _ rh (hh _ col mul add eq),ii,?_⟩
  intro x a b c d row
  obtain ⟨j,tb,_⟩ := am_total w rt b
  obtain ⟨k,tc,_⟩ := am_total w rt c
  obtain ⟨fx,gx,hx,ix⟩ := take x a j k d ⟨b,c,row,tb,tc⟩
  exact ⟨fx,⟨j,gx,particle_reassociate w ht tb am_one_left⟩,
    ⟨k,hx,particle_reassociate w ht tc am_one_left⟩,ix⟩

#print axioms FrameBasis
#print axioms particle_first_basis
#print axioms particle_second_basis
#print axioms particle_third_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
