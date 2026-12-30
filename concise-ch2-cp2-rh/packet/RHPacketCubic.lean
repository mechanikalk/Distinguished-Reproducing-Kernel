import RHPacketNormalize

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

/-- The entrywise cube from the selected equation, taken before
    any quadratic sum over the labels. -/
def PacketCubic (Q : X → X → Prop) (e o : X) {ι : Type}
    (F : ι → ι → X → Prop) (i j : ι) (z : X) :=
  ∃ a, F i j a ∧ hs_cube Q e o a z

theorem packet_cube_unique (w : rw_marked Q e o f M D P)
    (one : ∀ i j a b, F i j a → F i j b → SameRow Q a b)
    (p : PacketCubic Q e o F α β x) (q : PacketCubic Q e o F α β y) :
    SameRow Q x y := by
  obtain ⟨a,h,_,aa,ax⟩ := p
  obtain ⟨b,g,_,bb,by'⟩ := q
  have ab := one _ _ _ _ h g
  exact am_congr w ax by' ab (am_congr w aa bb ab ab)

/-- Grow the unit table by the same factor three times and identify
    the result with the pointwise cube. -/
theorem packet_powers (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H)
    (one : ∀ i j a b, F i j a → F i j b → SameRow Q a b)
    (axis : ∀ i j a, F i j a → Aligned Q e a)
    (grow : ∀ G : ι → ι → X → Prop,
      (∀ i j a b, I i → I j → G i j a → G i j b → SameRow Q a b) →
      (∀ i j a, I i → I j → G i j a → Aligned Q e a) →
      PacketPositive Q e o I H G → PacketPositive Q e o I H (PacketProduct Q e o F G)) :
    PacketPositive Q e o I H F ∧ PacketPositive Q e o I H (PacketCubic Q e o F) := by
  have first : PacketPositive Q e o I H F := by
    have p := grow (fun _ _ r => r = e) (fun _ _ a b _ _ (ha : a = e) (hb : b = e) => by
      cases ha
      cases hb
      exact am_refl) (fun _ _ a _ _ (h : a = e) => by cases h; exact am_unit) (packet_unit w pin sum)
    refine packet_map sum p ?_
    rintro i j b _ _ ⟨a,t,h,rfl,ae⟩
    have ab := am_congr w (am_one_right w (axis _ _ _ h)) ae am_refl am_refl
    have eq := pin (rw_exact pin (axis _ _ _ h)) (am_rev ab)
    cases eq
    exact h
  have square := grow F (fun i j a b _ _ => one i j a b)
    (fun i j a _ _ => axis i j a) first
  have cube : PacketPositive Q e o I H (PacketProduct Q e o F (PacketProduct Q e o F F)) := by
    refine grow _ ?_ ?_ square
    · rintro _ _ _ _ _ _ ⟨_,_,a,b,p⟩ ⟨_,_,c,d,q⟩
      exact am_congr w p q (one _ _ _ _ a c) (one _ _ _ _ b d)
    rintro _ _ _ _ _ ⟨_,_,_,b,p⟩
    exact am_closed w p (axis _ _ _ b)
  refine ⟨first,packet_map sum cube ?_⟩
  rintro i j z _ _ ⟨a,t,h,⟨b,c,r,s,bc⟩,at'⟩
  exact ⟨a,h,t,am_move w bc (one _ _ _ _ r h) (one _ _ _ _ s h) am_refl,at'⟩

/-- Ordinary coefficient vectors give one complete nonnegative
    quadratic value, independent of names chosen in the two sums. -/
theorem packet_evaluate (w : rw_marked Q e o f M D P) (sum : IndexSum Q o I H)
    (one : ∀ i j a b, F i j a → F i j b → SameRow Q a b)
    (p : PacketPositive Q e o I H F) (c : ι → X) (axis : ∀ i, I i → Aligned Q e (c i)) :
    let read := PacketQuadratic Q e o H (fun i x => x = c i) F
    (∃ t, read t) ∧ (∀ t, read t → ro_real_square Q e o t) ∧
      ∀ t u, read t → read u → SameRow Q t u := by
  intro read
  have vec : PacketVector Q e I (fun i x => x = c i) :=
    ⟨fun i _ => ⟨_,rfl⟩,fun i _ h r => r.symm ▸ axis i h,
      fun _ _ _ _ x y => by cases x; cases y; exact am_refl⟩
  have single : ∀ t u, read t → read u → SameRow Q t u :=
    fun _ _ => packet_single w sum vec (fun i j a b _ _ => one i j a b)
  obtain ⟨t,h,nonneg⟩ := p _ vec
  exact ⟨⟨t,h⟩,fun u r => ro_transport w nonneg (single t u h r),single⟩

#print axioms PacketCubic
#print axioms packet_cube_unique
#print axioms packet_powers
#print axioms packet_evaluate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
