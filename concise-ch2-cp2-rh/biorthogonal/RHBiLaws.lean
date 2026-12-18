import RHBiFrame


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

/-- Both inverse products, the column formula, and duality on the
    actual homogeneous space of the two signed forms. -/
def BiLaws (Q : X → X → Prop) (e o : X) (sign : Bool) (I : ι → Prop)
    (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) :=
  let G := fun i j => hs_form Q e o sign (Y i) (Y j)
  let B := BiInverse Q e o sign I Y
  (∀ i, I i → ∃ A, BiDual Q e o sign I Y i A) ∧
  (∀ i j, I i → I j → ∃ x, B i j x ∧ ∀ y, B i j y → SameRow Q x y) ∧
  (∀ i j x y, I i → I j → B i j x → B j i y → am_star Q e o x y) ∧
  (∀ i A, I i → BiDual Q e o sign I Y i A →
    H (fun k z => ∃ b c, B k i b ∧ am_star Q e o b c ∧ am_mul Q e o c (Y k).1 z) A.1 ∧
    H (fun k z => ∃ b c, B k i b ∧ am_star Q e o b c ∧ am_mul Q e o c (Y k).2 z) A.2 ∧
    hs_form Q e o sign (Y i) A e ∧
    (∀ j, I j → j ≠ i → hs_form Q e o sign (Y j) A o) ∧
    (∀ j C x, I j → BiDual Q e o sign I Y j C → (B i j x ↔ hs_form Q e o sign A C x)) ∧
    ∀ C, BiDual Q e o sign I Y i C → SameRow Q A.1 C.1 ∧ SameRow Q A.2 C.2) ∧
  ∀ i j, I i → I j →
    IndexProduct Q e o H B G i i e ∧ IndexProduct Q e o H G B i i e ∧
    (i ≠ j → IndexProduct Q e o H B G i j o ∧ IndexProduct Q e o H G B i j o) ∧
    (∀ x y, IndexProduct Q e o H B G i j x → IndexProduct Q e o H G B i j y → SameRow Q x y) ∧
    (DistinctAxis Q e → ∀ x,
      (IndexProduct Q e o H B G i j x ↔ (i = j ∧ x = e) ∨ (i ≠ j ∧ x = o)) ∧
      (IndexProduct Q e o H G B i j x ↔ (i = j ∧ x = e) ∨ (i ≠ j ∧ x = o)))

theorem bi_laws (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) (ind : BiIndependent Q e o I Y) :
    BiLaws Q e o sign I H Y := by
  unfold BiLaws
  intro G B
  have total := (bi_iff w sum ry nr).mp ind
  refine ⟨total,?_,fun _ _ _ _ hi hj => bi_hermitian w sum ry nr hi hj,?_,?_⟩
  · intro i j hi hj
    obtain ⟨x,h⟩ := bi_pair_total w ry total hi hj
    exact ⟨x,h,fun _ => bi_single w sum ry nr hi hj h⟩
  · intro i A hi ha
    obtain ⟨a,b⟩ := bi_formula w sum ry nr total hi ha
    refine ⟨a,b,hs_swap w ha.2.1 am_star_one,fun j hj ne => hs_swap w (ha.2.2 j hj ne) am_star_zero,
      ?_,fun _ => bi_unique w sum ry nr hi ha⟩
    intro j C x hj hc
    refine ⟨?_,fun v => ⟨A,C,ha,hc,v⟩⟩
    rintro ⟨_,_,u,v,g⟩
    obtain ⟨p,q⟩ := bi_unique w sum ry nr hi u ha
    obtain ⟨r,s⟩ := bi_unique w sum ry nr hj v hc
    exact hs_move w g p q r s
  intro i j hi hj
  obtain ⟨l,r,n,g⟩ := bi_products w sum ry nr total hi hj
  exact ⟨l,r,n,g,fun pin => bi_identity w pin sum ry nr total hi hj⟩

theorem bi_domain (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1)
    (nr : ∀ A, ¬ PacketRadical Q e o sign I Y A) :
    BiIndependent Q e o I Y ↔ BiLaws Q e o sign I H Y :=
  ⟨bi_laws w sum ry nr,fun law => (bi_iff w sum ry nr).mpr law.1⟩

/-- Compact positivity and a single positive direction on the other
    face discharge the radical test on their respective domains. -/
theorem bi_faces (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H) (ry : ∀ i, I i → Aligned Q e (Y i).1) :
    (BiIndependent Q e o I Y ↔ BiLaws Q e o true I H Y) ∧
    ∀ U x, PacketSpan Q e o I Y U → hs_form Q e o false U U x → ro_positive Q e o x →
      (BiIndependent Q e o I Y ↔ BiLaws Q e o false I H Y) := by
  constructor
  · apply bi_domain w sum ry
    rintro A ⟨nz,h,rad⟩
    exact nz ((hs_anisotropic w).mp (rad A h))
  intro U x hu read pos
  apply bi_domain w sum ry
  rintro A ⟨nz,h,rad⟩
  exact nz (packet_nondegenerate w read pos (PacketSpan Q e o I Y) hu h rad)

#print axioms BiLaws
#print axioms bi_laws
#print axioms bi_domain
#print axioms bi_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
