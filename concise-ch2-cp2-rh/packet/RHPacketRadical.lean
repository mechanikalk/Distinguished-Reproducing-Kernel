import RHRowPacket
import RHIndexMatrix

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a x t : X} {sign : Bool} {A B : X × X}
variable {ι : Type} {I : ι → Prop} {H : (ι → X → Prop) → X → Prop}
variable {Y : ι → X × X} {c : ι → X}

/-- Both components of the homogeneous sum use the same enumeration
    and the same coefficients. The second component is a plane vector. -/
def PacketLift (Q : X → X → Prop) (e o : X) {ι : Type}
    (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (c : ι → X) (A : X × X) :=
  H (fun i => am_mul Q e o (c i) (Y i).1) A.1 ∧
  H (fun i => am_mul Q e o (c i) (Y i).2) A.2

/-- Least linear span, including the zero vector for the empty packet.
    Equal coordinate rows represent the same vector. -/
def PacketSpan (Q : X → X → Prop) (e o : X) {ι : Type}
    (I : ι → Prop) (Y : ι → X × X) (A : X × X) :=
  ∀ S : X × X → Prop, S (o,o) → (∀ i, I i → S (Y i)) →
    (∀ U V k, S U → hs_smul Q e o k U V → S V) →
    (∀ U V W : X × X, S U → S V → IntrinsicSum Q U.1 V.1 W.1 →
      IntrinsicSum Q U.2 V.2 W.2 → S W) →
    (∀ U V : X × X, S U → SameRow Q U.1 V.1 → SameRow Q U.2 V.2 → S V) → S A

/-- The coefficient multiplies the comparison in the first slot. The
    graph avoids a simultaneous choice of representatives for the matrix. -/
def PacketLeft (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (I : ι → Prop) (H : (ι → X → Prop) → X → Prop) (Y : ι → X × X) (c : ι → X) :=
  ∀ j, I j → H (fun i z => ∃ a, hs_form Q e o sign (Y i) (Y j) a ∧
    am_mul Q e o (c i) a z) o

/-- A radical witness must itself be nonzero in the homogeneous carrier. -/
def PacketRadical (Q : X → X → Prop) (e o : X) (sign : Bool) {ι : Type}
    (I : ι → Prop) (Y : ι → X × X) (A : X × X) :=
  ¬ (SameRow Q A.1 o ∧ SameRow Q A.2 o) ∧ PacketSpan Q e o I Y A ∧
    ∀ B, PacketSpan Q e o I Y B → hs_form Q e o sign A B o

/-- With named entries this is the zero action of the transpose, so
    the coefficient vector is in the left kernel of the original Gram matrix. -/
theorem packet_transpose (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    {N : ι → ι → X} (entry : ∀ i j, I i → I j → hs_form Q e o sign (Y i) (Y j) (N i j)) :
    PacketLeft Q e o sign I H Y c ↔
      IndexAction Q e o I H (fun i j => N j i) c (fun _ => o) := by
  constructor
  · intro left j hj
    refine index_map sum (left j hj) ?_
    rintro i _ hi ⟨a,h,m⟩
    exact am_move w m am_refl (hs_unique w h (entry i j hi hj)) am_refl
  intro act j hj
  exact index_map sum (act j hj) (fun i _ hi m => ⟨N i j,entry i j hi hj,m⟩)

theorem packet_lift (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (rc : ∀ i, I i → Aligned Q e (c i)) (Y : ι → X × X) :
    ∃ A, PacketLift Q e o H Y c A := by
  have get (i : ι) (hi : I i) (x : X) : ∃ y, am_mul Q e o (c i) x y := by
    obtain ⟨y,h,_⟩ := am_total w (rc i hi) x
    exact ⟨y,h⟩
  obtain ⟨a,ha⟩ := index_total (u':=fun i => am_mul Q e o (c i) (Y i).1)
    w sum (fun i hi => get i hi (Y i).1)
  obtain ⟨x,hx⟩ := index_total (u':=fun i => am_mul Q e o (c i) (Y i).2)
    w sum (fun i hi => get i hi (Y i).2)
  exact ⟨(a,x),ha,hx⟩

theorem packet_span (sum : IndexSum Q o I H) (lift : PacketLift Q e o H Y c A) :
    PacketSpan Q e o I Y A := by
  intro S zero col scale add _
  refine sum (fun J F => (∀ i, J i → S (Y i)) →
    ∀ a x, F (fun i => am_mul Q e o (c i) (Y i).1) a →
      F (fun i => am_mul Q e o (c i) (Y i).2) x → S (a,x)) ?_ ?_ col A.1 A.2 lift.1 lift.2
  · intro _ a x ha hx
    cases ha
    cases hx
    exact zero
  rintro J F i ih _ all a x ⟨p,u,hp,hu,pu⟩ ⟨q,v,hq,hv,qv⟩
  exact add (p,q) (u,v) (a,x) (ih (fun j hj => all j (.inl hj)) p q hp hq)
    (scale (Y i) (u,v) (c i) (all i (.inr rfl)) ⟨hu,hv⟩) pu qv

/-- Evaluate the finite sum at an arbitrary probe. Every summand uses
    its actual signed comparison before multiplication by the coefficient. -/
theorem packet_read (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (lift : PacketLift Q e o H Y c A) (rb : Aligned Q e B.1)
    (out : H (fun i z => ∃ r, hs_form Q e o sign (Y i) B r ∧ am_mul Q e o (c i) r z) t) :
    hs_form Q e o sign A B t := by
  refine sum (fun _ F => ∀ a x t, F (fun i => am_mul Q e o (c i) (Y i).1) a →
    F (fun i => am_mul Q e o (c i) (Y i).2) x →
    F (fun i z => ∃ r, hs_form Q e o sign (Y i) B r ∧ am_mul Q e o (c i) r z) t →
    hs_form Q e o sign (a,x) B t) ?_ ?_ A.1 A.2 t lift.1 lift.2 out
  · intro a x t ha hx ht
    cases ha
    cases hx
    cases ht
    obtain ⟨_,bb⟩ := hs_total w sign rb rb B.2 B.2
    exact hs_first w bb am_zero_left am_zero_left am_zero_left
  rintro J F i ih _ a x t ⟨p,u,hp,hu,pu⟩ ⟨q,v,hq,hv,qv⟩ ⟨r,z,hr,⟨_,edge,m⟩,rz⟩
  exact hs_add w (ih p q r hp hq hr) (hs_first w edge hu hv m) pu qv rz

/-- A zero total can be recorded at the actual origin, including
    the empty enumeration, without requiring separated point names. -/
theorem packet_zero (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    {u : ι → X → Prop} (h : H u a) (az : SameRow Q a o) : H u o := by
  refine sum (fun _ F => ∀ a, F u a → SameRow Q a o → F u o)
    (fun _ _ _ => rfl) ?_ a h az
  rintro _ _ _ _ _ _ ⟨p,q,hp,hq,pq⟩ eq
  exact ⟨p,q,hp,hq,(ag_rows w am_refl am_refl eq).mp pq⟩

/-- Orthogonality on the generating packet extends to its entire
    span by conjugate symmetry and linearity in the first slot. -/
theorem packet_perp (w : rw_marked Q e o f M D P) (ra : Aligned Q e A.1) :
    (∀ i, I i → hs_form Q e o sign A (Y i) o) ↔
    ∀ B, PacketSpan Q e o I Y B → hs_form Q e o sign A B o := by
  constructor
  · intro h B span
    obtain ⟨_,aa⟩ := hs_total w sign ra ra A.2 A.2
    have zero := ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
    have rev : hs_form Q e o sign B A o :=
      span (fun U => hs_form Q e o sign U A o)
        (hs_first w aa am_zero_left am_zero_left am_zero_left)
        (fun i hi => hs_swap w (h i hi) am_star_zero)
        (fun _ _ _ g m => hs_first w g m.1 m.2 (am_zero_right w (ad_axis w m.1)))
        (fun _ _ _ g k l r => hs_add w g k l r zero)
        (fun _ _ g l r => hs_move w g l r am_refl am_refl)
    exact hs_swap w rev am_star_zero
  exact fun h i hi => h (Y i) (fun _ _ col _ _ _ => col i hi)

/-- The kernel test is exact in both directions, even when the sum of
    the vectors is zero. Nonzero coefficients alone give no such guarantee. -/
theorem packet_kernel (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (rc : ∀ i, I i → Aligned Q e (c i))
    (lift : PacketLift Q e o H Y c A) :
    PacketLeft Q e o sign I H Y c ↔
      ∀ B, PacketSpan Q e o I Y B → hs_form Q e o sign A B o := by
  have ra := index_axis (u':=fun i => am_mul Q e o (c i) (Y i).1) w sum
    (fun i _ hi m => am_closed w m (ry i hi)) lift.1
  refine Iff.trans ?_ (packet_perp (Y:=Y) (I:=I) (A:=A) w ra)
  constructor
  · exact fun left j hj => packet_read (B:=Y j) w sum lift (ry j hj) (left j hj)
  intro h j hj
  obtain ⟨t,out⟩ := index_total (u':=fun i z => ∃ r, hs_form Q e o sign (Y i) (Y j) r ∧
    am_mul Q e o (c i) r z) w sum (by
      intro i hi
      obtain ⟨r,edge⟩ := hs_total w sign (ry i hi) (ry j hj) (Y i).2 (Y j).2
      obtain ⟨z,m,_⟩ := am_total w (rc i hi) r
      exact ⟨z,r,edge,m⟩)
  exact packet_zero w sum out (hs_unique w
    (packet_read (B:=Y j) w sum lift (ry j hj) out) (h j hj))

/-- CDI 265. The sum from a left kernel vector lies in the span,
    annihilates each generator and the whole span, and is itself null.
    Its nonvanishing is precisely the remaining witness condition. -/
theorem packet_radical (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (ry : ∀ i, I i → Aligned Q e (Y i).1) (rc : ∀ i, I i → Aligned Q e (c i))
    (lift : PacketLift Q e o H Y c A) (left : PacketLeft Q e o sign I H Y c) :
    PacketSpan Q e o I Y A ∧ (∀ j, I j → hs_form Q e o sign A (Y j) o) ∧
      (∀ B, PacketSpan Q e o I Y B → hs_form Q e o sign A B o) ∧
      hs_form Q e o sign A A o ∧
      (PacketRadical Q e o sign I Y A ↔ ¬ (SameRow Q A.1 o ∧ SameRow Q A.2 o)) := by
  have span := packet_span sum lift
  have perp := (packet_kernel (sign:=sign) w sum ry rc lift).mp left
  exact ⟨span,fun j hj => packet_read (B:=Y j) w sum lift (ry j hj) (left j hj),
    perp,perp A span,fun witness => witness.1,fun nz => ⟨nz,span,perp⟩⟩

#print axioms PacketLift
#print axioms PacketSpan
#print axioms PacketLeft
#print axioms PacketRadical
#print axioms packet_transpose
#print axioms packet_lift
#print axioms packet_span
#print axioms packet_read
#print axioms packet_zero
#print axioms packet_perp
#print axioms packet_kernel
#print axioms packet_radical
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
