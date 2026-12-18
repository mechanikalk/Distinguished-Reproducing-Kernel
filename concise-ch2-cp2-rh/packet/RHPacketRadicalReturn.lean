import RHRowPacket
import RHPacketRadical
import RHPacketInertia
import RHBallBound

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f x y : X} {sign : Bool} {A : X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {c : ι → X}

/-- Every relation among the lifts lies in the left kernel, regardless
    of the signature and of degeneracy of the span. -/
theorem packet_zero_lift (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (rc : ∀ i, I i → Aligned Q e (c i))
    (lift : PacketLift Q e o H Y c A) (zero : SameRow Q A.1 o ∧ SameRow Q A.2 o) :
    PacketLeft Q e o sign I H Y c := by
  refine (packet_kernel (sign:=sign) w sum ry rc lift).mpr
    ((packet_perp (A:=A) (Y:=Y) (I:=I) w (am_along (am_null w) (am_rev zero.1))).mp ?_)
  intro i hi
  obtain ⟨_,yy⟩ := hs_total w sign (ry i hi) (ry i hi) (Y i).2 (Y i).2
  exact hs_move w (hs_first w yy am_zero_left am_zero_left am_zero_left)
    (am_rev zero.1) (am_rev zero.2) am_refl am_refl

/-- For each coefficient vector, the Gram kernel agrees with the linear
    relations on the compact face. On the other face a single interior
    vector anywhere in the span gives the same conclusion. -/
theorem packet_dependence (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (rc : ∀ i, I i → Aligned Q e (c i))
    (lift : PacketLift Q e o H Y c A) :
    (PacketLeft Q e o true I H Y c ↔ SameRow Q A.1 o ∧ SameRow Q A.2 o) ∧
    ∀ B i, PacketSpan Q e o I Y B → hs_form Q e o false B B i → ro_positive Q e o i →
      (PacketLeft Q e o false I H Y c ↔ SameRow Q A.1 o ∧ SameRow Q A.2 o) := by
  have span := packet_span sum lift
  constructor
  · refine ⟨?_,packet_zero_lift w sum ry rc lift⟩
    intro left
    exact (hs_anisotropic w).mp ((packet_kernel (sign:=true) w sum ry rc lift).mp left A span)
  intro B i inside bb positive
  exact ⟨fun left => packet_nondegenerate (A:=B) (B:=A) w bb positive
    (PacketSpan Q e o I Y) inside span ((packet_kernel (sign:=false) w sum ry rc lift).mp left),
    packet_zero_lift w sum ry rc lift⟩

/-- Two normalized radical vectors agree. Their diagonal and mixed
    comparisons all vanish, forcing the squared distance to vanish. -/
theorem packet_boundary_unique (w : rw_marked Q e o f M D P)
    (one : PacketRadical Q e o false I Y (e,x)) (two : PacketRadical Q e o false I Y (e,y)) :
    SameRow Q x y := by
  have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨_,dist,_,eq⟩ := partner_trace w (one.2.2 _ one.2.1) (two.2.2 _ two.2.1)
    (one.2.2 _ two.2.1) (two.2.2 _ one.2.1) zero zero
  exact eq.mp ((an_group w).cancel dist zero am_refl)

/-- A nonzero radical vector has live leading coordinate. Rescaling it
    produces a null affine representative of the unique radical direction. -/
theorem packet_boundary (w : rw_marked Q e o f M D P)
    (witness : PacketRadical Q e o false I Y A) :
    ∃ k x, ¬ SameRow Q k o ∧ hs_smul Q e o k A (e,x) ∧
      PacketRadical Q e o false I Y (e,x) ∧ hs_form Q e o false (e,x) (e,x) o ∧
      ∀ y, PacketRadical Q e o false I Y (e,y) → SameRow Q x y := by
  obtain ⟨nz,span,perp⟩ := witness
  have null := perp A span
  have na : ¬ SameRow Q A.1 o := by
    intro ao
    obtain ⟨_,_,_,_,_,bc,diag,neg,total⟩ := null
    have p0 := (am_zero w bc).mpr (.inl ao)
    have c0 := (an_group w).cancel ((ag_rows w p0 am_refl am_refl).mp total)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1 am_refl
    exact nz ⟨ao,(ah_anisotropic w diag).mp ((hs_sign_zero w neg).mp c0)⟩
  obtain ⟨k,rk,nk,_,_,ka,_⟩ := am_inverse w (hs_args w null).1 na
  obtain ⟨x,kx,_⟩ := am_total w rk A.2
  have scale : hs_smul Q e o k A (e,x) := ⟨ka,kx⟩
  have here : PacketSpan Q e o I Y (e,x) := fun S zero col mul add move =>
    mul A (e,x) k (span S zero col mul add move) scale
  have point : PacketRadical Q e o false I Y (e,x) :=
    ⟨fun eq => am_one_live w eq.1,here,fun B h =>
      hs_first w (perp B h) ka kx (am_zero_right w rk)⟩
  exact ⟨k,x,nk,scale,point,point.2.2 _ here,fun _ => packet_boundary_unique w point⟩

/-- The datum supplies a common frame for all finite packets, with no
    matrix representatives, chosen basis or rank bound as inputs. -/
theorem packet_radical_return (h : Concise.ContactInput.datum Q) :
    ∃ e o K L, rax_solution Q e K L ∧ Origin Q o ∧
      hs_member K L (∀ (ι : Type) (I : ι → Prop) H (Y : ι → X × X) (c : ι → X),
        let W := PacketSpan Q e o I Y
        let left (sign : Bool) := PacketLeft Q e o sign I H Y c
        let rad := PacketRadical Q e o false I Y
        IndexSum Q o I H → (∀ i, I i → Aligned Q e (Y i).1) →
        (∀ i, I i → Aligned Q e (c i)) →
        (∃ A, PacketLift Q e o H Y c A) ∧
        (∀ A, PacketLift Q e o H Y c A →
          let zero := SameRow Q A.1 o ∧ SameRow Q A.2 o
          W A ∧ (∀ sign, left sign ↔ ∀ B, W B → hs_form Q e o sign A B o) ∧
          (left false → (∀ j, I j → hs_form Q e o false A (Y j) o) ∧
            hs_form Q e o false A A o ∧ (rad A ↔ ¬ zero)) ∧
          (left true ↔ zero) ∧
          ∀ B i, W B → hs_form Q e o false B B i → ro_positive Q e o i →
            (left false ↔ zero)) ∧
        ∀ A, rad A → ∃ k x, ¬ SameRow Q k o ∧ hs_smul Q e o k A (e,x) ∧
          rad (e,x) ∧ hs_form Q e o false (e,x) (e,x) o ∧
          ∀ y, rad (e,y) → SameRow Q x y) := by
  obtain ⟨e,K,L,s,_⟩ := hs_exact_criterion.mp h
  obtain ⟨o,_,_,_,_,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
  refine ⟨e,o,K,L,s,ra_origin w,(hs_member_rule s _).mp ?_⟩
  intro ι I H Y c W left rad sum ry rc
  refine ⟨packet_lift w sum rc Y,?_,fun _ => packet_boundary w⟩
  intro A lift zero
  refine ⟨packet_span sum lift,fun sign => packet_kernel (sign:=sign) w sum ry rc lift,
    ?_,packet_dependence w sum ry rc lift⟩
  intro kernel
  obtain ⟨_,gen,_,null,iff⟩ := packet_radical w sum ry rc lift kernel
  exact ⟨gen,null,iff⟩

#print axioms packet_zero_lift
#print axioms packet_dependence
#print axioms packet_boundary_unique
#print axioms packet_boundary
#print axioms packet_radical_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
