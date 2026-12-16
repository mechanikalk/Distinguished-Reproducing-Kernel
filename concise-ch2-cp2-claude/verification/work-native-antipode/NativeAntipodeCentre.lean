import NativeAntipodeMotion

/-! Detect the origin and opposite pairs through label-preserving motions of the whole table. Indistinguishable rows count as fixed even when different representatives are used. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def TableCentre (A : X → X → X → Prop) (z : X) :=
  ∀ D, Transport A D → D z z

def TableOpposite (A : X → X → X → Prop) (x y : X) :=
  ∃ D, Transport A D ∧ D x y ∧ D y x ∧
    ∀ z w, D z w → (∀ b k, A z b k ↔ A w b k) → TableCentre A z

variable (h : FactorGeometry Q e f o) (hv : RowGraph Q e f o A)
include h hv

theorem reading_bridge (r : Transport A D) : Bridge Q Q D := by
  obtain ⟨_,_,c⟩ := cut_exists h
  have cut := contact_cut h hv c
  refine ⟨r.1,r.2.1,?_⟩
  intro x y u t a b
  exact (cut x y).symm.trans ((exists_congr fun _ =>
    and_congr Iff.rfl (r.2.2 a b _)).trans (cut u t))

theorem half_transport : Transport A (HalfTurn Q) :=
  ⟨(half_turn h.spine).1.total,(half_turn h.spine).1.onto,fun r s => half_reading h hv r s⟩

theorem centre_iff (z : X) : TableCentre A z ↔ z=o :=
  ⟨fun c => half_fixed h.spine (c _ (half_transport h hv)) (fun _ => Iff.rfl),
    fun eq _ r => eq.symm ▸ h.spine.bridge_pin (reading_bridge h hv r)⟩

theorem reading_rows (z w : X) : (∀ b k, A z b k ↔ A w b k) ↔ SameRow Q z w := by
  constructor
  · obtain ⟨_,_,c⟩ := cut_exists h
    have cut := contact_cut h hv c
    exact fun r b => (cut z b).symm.trans
      ((exists_congr fun _ => and_congr Iff.rfl (r b _)).trans (cut w b))
  intro r b k
  obtain ⟨_,l,m⟩ := (negate_square h.spine z w).mpr r
  have a := (half_iff h.spine _ _).mpr (negate_reverse h.spine l)
  have d := (half_iff h.spine _ _).mpr m
  obtain ⟨_,t⟩ := (half_transport h hv).2.1 b
  exact (half_reading h hv a t k).symm.trans (half_reading h hv d t k)

theorem table_opposite_iff (x y : X) : TableOpposite A x y ↔ HalfTurn Q x y := by
  have p := h.spine
  constructor
  · rintro ⟨_,r,u,v,fix⟩
    obtain ⟨z,add⟩ := sum_full p x y
    obtain ⟨w,d⟩ := r.1 z
    have same := (sum_laws p).comm add (push_sum (reading_bridge h hv r) u v d add)
    have eq := (centre_iff h hv z).mp (fix z w d ((reading_rows h hv z w).mpr same))
    exact (half_iff p _ _).mpr (eq ▸ add)
  intro k
  exact ⟨_,half_transport h hv,k,(half_iff p _ _).mpr (negate_reverse p ((half_iff p _ _).mp k)),
    fun z w a b => (centre_iff h hv z).mpr (half_fixed p a ((reading_rows h hv z w).mp b))⟩

#print axioms TableCentre
#print axioms TableOpposite
#print axioms reading_bridge
#print axioms half_transport
#print axioms centre_iff
#print axioms reading_rows
#print axioms table_opposite_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
