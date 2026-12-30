import RHPacketRadicalReturn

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

/-- Realized interior packets have index one in the direction of
    the leading coordinate. The paper writes the form with the opposite
    sign. In either convention the entire span is nondegenerate. -/
theorem packet_interior (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧
    hs_member K L (∀ (ι : Type) (I : ι → Prop) (Y : ι → X × X),
      let S := PacketSpan Q e o I Y
      let F := hs_form Q e o false
      let timelike (A : X × X) := ∃ i, F A A i ∧ ro_positive Q e o i
      (∃ i, I i ∧ timelike (Y i)) →
      (∃ A, S A ∧ timelike A) ∧
      (∀ A B, S A → S B → timelike A → timelike B → ¬ F B A o) ∧
      (∀ A B j, timelike A → F B A o → F B B j →
        (SameRow Q B.1 o ∧ SameRow Q B.2 o) ∨ ∃ t, ro_positive Q e o t ∧ IntrinsicSum Q j t o) ∧
      ∀ A, ¬ PacketRadical Q e o false I Y A) := by
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp ?_⟩
  rintro ι I Y S F timelike ⟨i,hi,d,dd,pd⟩
  have inside : S (Y i) := fun _ _ col _ _ _ => col i hi
  obtain ⟨_,one⟩ := packet_index w S inside dd pd
  refine ⟨⟨Y i,inside,d,dd,pd⟩,?_,?_,?_⟩
  · rintro A B ha hb ⟨a,aa,pa⟩ ⟨b,bb,pb⟩
    exact one _ _ _ _ ha hb aa pa bb pb
  · rintro A B j ⟨k,aa,pk⟩ off bb
    exact packet_orthogonal (A:=A) (B:=B) w aa pk off bb
  rintro B ⟨live,hb,rad⟩
  exact live (packet_nondegenerate w dd pd S inside hb rad)

/-- Two distinct labels for the very same interior point. Their Gram
    matrix has a nonzero left-kernel vector and the span has no radical.
    Both signs and both selected kernel readings take unit values. -/
theorem packet_duplicate (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧
      hs_member K L (
        let Y (_ : Bool) := (e,o)
        ∃ (I : Bool → Prop) (H : (Bool → X → Prop) → X → Prop) (c : Bool → X),
          IndexSum Q o I H ∧ (∀ i, I i) ∧
          (∀ i, Aligned Q e (c i)) ∧ (¬ SameRow Q (c false) o) ∧
          IntrinsicSum Q (c false) (c true) o ∧
          (∀ sign i j, hs_form Q e o sign (Y i) (Y j) e) ∧
          K o o e ∧ L o o e ∧
          PacketLift Q e o H Y c (o,o) ∧
          (∀ sign, PacketLeft Q e o sign I H Y c) ∧
          (∀ A, ¬ PacketRadical Q e o false I Y A)) := by
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp ?_⟩
  intro Y
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  have rn := az_diff_axis w am_unit (am_null w) en
  let c : Bool → X := fun j => Bool.rec (motive:=fun _ => X) e n j
  have aligned (j : Bool) : Aligned Q e (c j) := by
    cases j
    · exact am_unit
    exact rn
  let I (i : Bool) := (False ∨ i = false) ∨ i = true
  let H := SumNext Q (SumNext Q (fun _ a => a = o) false) true
  have sum : IndexSum Q o I H := index_next (index_next index_empty (fun h => h))
    (fun h => h.elim False.elim (fun eq => Bool.noConfusion eq))
  have all (i : Bool) : I i := by
    cases i
    · exact .inl (.inr rfl)
    exact .inr rfl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have lift : PacketLift Q e o H Y c (o,o) :=
    ⟨⟨e,n,⟨o,e,rfl,am_one_left,(zero e).1⟩,am_one_right w rn,en⟩,
     ⟨o,o,⟨o,o,rfl,am_one_left,(zero o).1⟩,am_zero_right w rn,(zero o).1⟩⟩
  have unit (sign : Bool) : hs_pair Q e o sign e o e o e := by
    refine ⟨e,e,o,o,am_star_one,am_one_left,ap_null w (ra_origin w) o,?_,(zero e).2⟩
    cases sign
    · exact (zero o).1
    exact am_refl
  have cube : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  refine ⟨I,H,c,sum,all,aligned,am_one_live w,en,fun sign _ _ => unit sign,
    (k _ _ _).mpr ((hs_compact w).mpr ⟨e,unit true,cube⟩),?_,lift,
    fun sign => packet_zero_lift (sign:=sign) w sum (fun _ _ => am_unit)
      (fun i _ => aligned i) lift ⟨am_refl,am_refl⟩,?_⟩
  · exact (l _ _ _).mpr ((hs_partner w).mpr ⟨e,e,unit false,cube,.inr am_one_left⟩)
  rintro B ⟨nz,member,rad⟩
  have inside : PacketSpan Q e o I Y (e,o) := fun _ _ col _ _ _ => col false (all false)
  exact nz (packet_nondegenerate (A:=(e,o)) w (unit false) (ro_unit w)
    (PacketSpan Q e o I Y) inside member rad)

#print axioms packet_interior
#print axioms packet_duplicate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
