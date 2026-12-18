import RHPacketCubic

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C U V W : X × X}
variable {ι : Type} {α β : ι} {I : ι → Prop}
variable {H : (ι → X → Prop) → X → Prop} {Y : ι → X × X}

variable {F G J T : ι → ι → X → Prop} {R S : ι → X → Prop}

/-- Compact Gram positivity at all finite sizes. Positive diagonal
    normalization uses the reciprocal square roots just once per label. -/
theorem packet_compact (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i, I i → Aligned Q e (Y i).1) :
    let F (i j : ι) := hs_form Q e o true (Y i) (Y j)
    let N := Amplitude Q e o F
    let ps (G : ι → ι → X → Prop) :=
      PacketPositive Q e o I H G ∧ PacketPositive Q e o I H (PacketCubic Q e o G)
    ps F ∧ ((∀ i, I i → ¬ (SameRow Q (Y i).1 o ∧ SameRow Q (Y i).2 o)) → ps N) := by
  intro F N ps
  have one (i j : ι) (a b : X) (h : F i j a) (g : F i j b) := hs_unique w h g
  have raw : ps F := packet_powers w pin sum one (fun _ _ _ h => hs_axis w h)
    (fun _ => packet_factor w pin sum axis)
  refine ⟨raw,?_⟩
  intro live
  have pos (i : ι) (hi : I i) : ∃ d, F i i d ∧ ro_positive Q e o d := by
    obtain ⟨d,dd⟩ := hs_total w true (axis i hi) (axis i hi) (Y i).2 (Y i).2
    exact ⟨d,dd,compact_square w dd,fun zero => live i hi
      ((hs_anisotropic w).mp ((hs_zero w dd).mp zero))⟩
  refine packet_powers w pin sum (fun _ _ _ _ => packet_amp_single w one) ?_ ?_
  · rintro _ _ _ ⟨_,_,_,_,_,_,_,_,m⟩
    exact ad_axis w m
  intro G single ax p
  exact packet_amplitude w pin sum one pos (packet_factor w pin sum axis single ax p)

/-- The quadratic sum is defined and nonnegative for every vector
    of scalar coefficients. This assertion quantifies over all possible
    quadratic readings, including those of singular matrices. -/
theorem packet_positive (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧
    hs_member K L (
      (∀ x y z, K x y z ↔ PacketCubic Q e o (hs_form Q e o true) (e,x) (e,y) z) ∧
      ∀ (ι : Type) (I : ι → Prop) H (Y : ι → X × X) (c : ι → X),
        let F (i j : ι) := hs_form Q e o true (Y i) (Y j)
        let N := Amplitude Q e o F
        let ps (G : ι → ι → X → Prop) :=
          let read := PacketQuadratic Q e o H (fun i x => x = c i) G
          (∃ t, read t) ∧ (∀ t, read t → ro_real_square Q e o t) ∧
            ∀ t u, read t → read u → SameRow Q t u
        IndexSum Q o I H → (∀ i, I i → Aligned Q e (Y i).1) →
        (∀ i, I i → Aligned Q e (c i)) → ps F ∧ ps (PacketCubic Q e o F) ∧
        ((∀ i, I i → ¬ (SameRow Q (Y i).1 o ∧ SameRow Q (Y i).2 o)) →
          ps N ∧ ps (PacketCubic Q e o N))) := by
  obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp ⟨?_,?_⟩⟩
  · exact fun x y z => (k x y z).trans (hs_compact w)
  intro ι I H Y c F N ps sum axis coeff
  have give (G : ι → ι → X → Prop)
      (one : ∀ i j a b, G i j a → G i j b → SameRow Q a b)
      (p : PacketPositive Q e o I H G ∧ PacketPositive Q e o I H (PacketCubic Q e o G)) :
      ps G ∧ ps (PacketCubic Q e o G) :=
    ⟨packet_evaluate w sum one p.1 c coeff,packet_evaluate (F:=PacketCubic Q e o G) w sum
      (fun _ _ _ _ => packet_cube_unique w one) p.2 c coeff⟩
  have one (i j : ι) (a b : X) (h : F i j a) (g : F i j b) := hs_unique w h g
  obtain ⟨raw,normalize⟩ := packet_compact w pin sum axis
  obtain ⟨form,cubic⟩ := give F one raw
  exact ⟨form,cubic,fun live => give N (fun _ _ _ _ => packet_amp_single w one) (normalize live)⟩

#print axioms packet_compact
#print axioms packet_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
