import NativeContactDual

/-! The simultaneous half turn preserves every measured label. Its only fixed row identifies the origin, and it is the same half turn in any other presentation. -/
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

theorem half_fixed (p : Spine Q e f o) (r : HalfTurn Q x y) (s : SameRow Q x y) : x=o := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,gy⟩ := p.cover y
  obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gy s
  obtain ⟨l,k⟩ := negate_coords p gx gy ((half_iff p _ _).mp r)
  obtain rfl := p.pin (p.double_zero ⟨o,p.origin,l⟩)
  obtain rfl := p.pin (p.double_zero ⟨o,p.origin,k⟩)
  exact p.axis (zero_axis p.origin) (p.labels gx (p.row_zero (zero_axis p.origin)))

theorem half_factor (h : FactorGeometry Q e f o) (r : HalfTurn Q x u) (s : HalfTurn Q y t)
    (z : X) : RowFactor Q e f o x y z ↔ RowFactor Q e f o u t z := by
  have p := h.spine
  refine (row_factor p h.anchor _ _ _).trans (Iff.trans ?_ (row_factor p h.anchor _ _ _).symm)
  exact exists_congr fun _ => and_congr
    (negate_pairing p ((half_iff p _ _).mp r) ((half_iff p _ _).mp s) _) Iff.rfl

theorem half_measure (h : FactorGeometry Q e f o) (r : HalfTurn Q x u) (s : HalfTurn Q y t)
    (q b : X) : RowMeasure Q e f o x y q b ↔ RowMeasure Q e f o u t q b := by
  refine exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => ?_
  exact and_congr (half_factor h r r _) (and_congr (half_factor h s s _)
    (and_congr (half_factor h r s _) (and_congr (half_factor h s r _) Iff.rfl)))

theorem half_reading (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (r : HalfTurn Q x u) (s : HalfTurn Q y t) (z : X) : A x y z ↔ A u t z := by
  rcases v with l|l
  · exact (l x y z).trans ((exists_congr fun _ => half_measure h r s z _).trans (l u t z).symm)
  exact (l x y z).trans ((exists_congr fun _ => half_measure h r s _ z).trans (l u t z).symm)

variable (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A)
    (g : FactorGeometry P a i j) (w : RowGraph P a i j A)
include h v g w

theorem half_across : Bridge P P (HalfTurn Q) := by
  obtain ⟨_,_,c⟩ := cut_exists g
  have cut := contact_cut g w c
  have n := (half_turn h.spine).1
  refine ⟨n.total,n.onto,?_⟩
  intro x y u t r s
  exact (cut x y).symm.trans ((exists_congr fun _ =>
    and_congr Iff.rfl (half_reading h v r s _)).trans (cut u t))

theorem shared_origin : o=j := by
  have fixed := g.spine.bridge_pin (half_across h v g w)
  exact (half_fixed h.spine fixed (fun _ => Iff.rfl)).symm

theorem shared_rows (s : SameRow Q x y) : SameRow P x y := by
  have p := h.spine
  obtain ⟨_,r,t⟩ := (negate_square p x y).mpr s
  exact (half_across h v g w).same_row ((half_iff p _ _).mpr (negate_reverse p r))
    ((half_iff p _ _).mpr t)

theorem shared_half (r : HalfTurn Q x y) : HalfTurn P x y := by
  obtain ⟨z,add⟩ := sum_full g.spine x y
  have rev := (half_iff h.spine y x).mpr (negate_reverse h.spine ((half_iff h.spine x y).mp r))
  have d := half_across h v g w
  obtain ⟨_,k⟩ := d.left z
  have same := (sum_laws g.spine).comm add (push_sum d r rev k add)
  have eq := half_fixed h.spine k (shared_rows g w h v same)
  exact (half_iff g.spine _ _).mpr (eq.trans (shared_origin h v g w) ▸ add)

theorem common_half : o=j ∧ ∀ x y, HalfTurn Q x y ↔ HalfTurn P x y :=
  ⟨shared_origin h v g w,fun _ _ => ⟨shared_half h v g w,shared_half g w h v⟩⟩

#print axioms half_fixed
#print axioms half_factor
#print axioms half_measure
#print axioms half_reading
#print axioms half_across
#print axioms shared_origin
#print axioms shared_rows
#print axioms shared_half
#print axioms common_half
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
