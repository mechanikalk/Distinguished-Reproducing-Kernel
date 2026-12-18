import RHPacketInterior
import RHPacketPositive
import RHPacketSeriesNode
import RHPacketTrace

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

/-- All statements refer to the same relation, two tables, scalar
    unit and blank. The trace and series laws are checked on that frame.
    The two signatures use a common weighted lift in the kernel test. -/
def PacketGeometry (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) :=
  (∀ x y z, K x y z ↔ PacketCubic Q e o (hs_form Q e o true) (e,x) (e,y) z) ∧
  (∀ x y z, L x y z ↔ ∃ a, PacketCubic Q e o (hs_form Q e o false) (e,x) (e,y) a ∧
    ac_recip Q e o a z) ∧
  PacketSeriesLaws Q e o ∧ PacketTraceLaws Q e o ∧
  ∀ (ι : Type) (I : ι → Prop) H (Y : ι → X × X),
    let F (i j : ι) := hs_form Q e o true (Y i) (Y j)
    let G := Amplitude Q e o F
    let S := PacketSpan Q e o I Y
    let ps := PacketPositive Q e o I H
    IndexSum Q o I H → (∀ i, I i → Aligned Q e (Y i).1) →
    ps F ∧ ps (PacketCubic Q e o F) ∧
    ((∀ i, I i → ¬ (SameRow Q (Y i).1 o ∧ SameRow Q (Y i).2 o)) →
      ps G ∧ ps (PacketCubic Q e o G)) ∧
    (∀ c, (∀ i, I i → Aligned Q e (c i)) →
      ∃ A, PacketLift Q e o H Y c A ∧ S A ∧
        (∀ sign, PacketLeft Q e o sign I H Y c ↔ ∀ B, S B → hs_form Q e o sign A B o) ∧
        (PacketLeft Q e o true I H Y c ↔ SameRow Q A.1 o ∧ SameRow Q A.2 o) ∧
        ∀ B j, S B → hs_form Q e o false B B j → ro_positive Q e o j →
          (PacketLeft Q e o false I H Y c ↔ SameRow Q A.1 o ∧ SameRow Q A.2 o)) ∧
    (∀ B j, S B → hs_form Q e o false B B j → ro_positive Q e o j →
      ∀ A, ¬ PacketRadical Q e o false I Y A)

/-- Derive the consequences before recording them. -/
theorem packet_geometry (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    PacketGeometry Q e o K L := by
  refine ⟨fun x y z => (k x y z).trans (hs_compact w),?_,
    packet_series_laws w pin,packet_trace_laws w pin,?_⟩
  · intro x y z
    apply ((l x y z).trans (hs_partner w)).trans
    exact ⟨fun ⟨r,a,g,c,i⟩ => ⟨a,⟨r,g,c⟩,i⟩,fun ⟨a,⟨r,g,c⟩,i⟩ => ⟨r,a,g,c,i⟩⟩
  intro ι I H Y F G S ps sum axis
  obtain ⟨⟨raw,cube⟩,norm⟩ := packet_compact w pin sum axis
  refine ⟨raw,cube,norm,?_,?_⟩
  · intro c rc
    obtain ⟨A,ha⟩ := packet_lift w sum rc Y
    exact ⟨A,ha,packet_span sum ha,fun sign => packet_kernel (sign:=sign) w sum axis rc ha,
      packet_dependence w sum axis rc ha⟩
  rintro B j member bb pj A ⟨nz,ha,rad⟩
  exact nz (packet_nondegenerate w bb pj S member ha rad)

/-- The reverse implication recovers the original input directly
    from the solution and axis condition. No packet law supplies a premise
    to the derivation of that solution. -/
theorem packet_closure :
    Concise.ContactInput.datum Q ↔
    ∃ e o K L, rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (PacketGeometry Q e o K L) := by
  constructor
  · intro h
    obtain ⟨e,K,L,s,pin⟩ := hs_exact_criterion.mp h
    obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact ⟨e,o,K,L,s,pin,ra_origin w,(hs_member_rule s _).mp (packet_geometry w pin k l)⟩
  rintro ⟨e,_,K,L,s,pin,_⟩
  exact hs_exact_criterion.mpr ⟨e,K,L,s,pin⟩

/-- A closed example, including the readback on the two actual tables. -/
theorem packet_model :
    ∃ (X : Type) (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop),
      Concise.ContactInput.datum Q ∧ rax_solution Q e K L ∧ DistinctAxis Q e ∧ Origin Q o ∧
      hs_member K L (PacketGeometry Q e o K L) ∧ PacketGeometry Q e o K L := by
  obtain ⟨X,Q,h⟩ := hs_direct_datum
  obtain ⟨e,o,K,L,s,pin,zero,member⟩ := packet_closure.mp h
  exact ⟨X,Q,e,o,K,L,h,s,pin,zero,member,hs_member_read member⟩

#print axioms PacketGeometry
#print axioms packet_geometry
#print axioms packet_closure
#print axioms packet_model
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
