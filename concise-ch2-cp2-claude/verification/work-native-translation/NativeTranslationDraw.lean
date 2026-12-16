import NativeTranslationBalance

/-! Two geometric constructions on the scalar axis. Addition uses one forward movement, multiplication a centred parallel or collapse to the origin. -/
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

def ShiftAdd (Q : X → X → Prop) (e f o x y z : X) :=
  Radial Q e x ∧ Radial Q e y ∧ Radial Q e z ∧
    ∃ M, AlongPencil Q f M ∧ M o x ∧ M y z

def CentreMul (Q : X → X → Prop) (e f o x y z : X) :=
  Same Q f o y ∧ ((x=o ∧ z=o) ∨
    ∃ M, Generation.Parallel Q M ∧ M o o ∧ M e x ∧ M y z)

def ReadPair (Q : X → X → Prop) (e o x y z : X) :=
  Radial Q e z ∧ ∀ (M : X → X → Prop) a b, Generation.Parallel Q M →
    M o o → M e a → M y b → (Q z a ↔ Q x b)

variable (p : Spine Q e f o)
include p

theorem shift_add (x y z : X) : ShiftAdd Q e f o x y z ↔ Projective.plus Q e x y z := by
  refine and_congr_right fun rx => and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨_,m,ma,mx⟩
    exact along_adds p p.upright m ma mx
  intro h
  have l := sum_laws p
  exact ⟨_,slide_relation (natural_shift l p.upright ((p.low x).mp rx)),
    (l.reversible.zero p.origin x).2,h⟩

theorem centre_mul (x y z : X) : CentreMul Q e f o x y z ↔ Projective.times Q e x y z := by
  refine Iff.trans ?_ (p.incidence.projective_times p.moves x y z).symm
  refine Iff.trans (and_congr (p.low y).symm Iff.rfl) ?_
  constructor
  · rintro ⟨ry,⟨rfl,rfl⟩|⟨_,m,mo,mx,my⟩⟩
    · exact p.times_zero_left ry
    exact p.parallel_product m mo mx ry my
  intro h
  obtain ⟨rx,ry⟩ := product_axes h
  refine ⟨ry,?_⟩
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact .inl ⟨rfl,p.incidence.rays.single h (p.times_zero_left ry)⟩
  obtain ⟨_,_,m,ho,mo,mx⟩ := p.scale x rx nx
  obtain rfl := p.pin ho
  exact .inr ⟨_,m,mo,mx,p.parallel_at m mo mx h⟩

theorem read_pair (x y z : X) : ReadPair Q e o x y z ↔ Projective.pairing Q e x y z := by
  refine ⟨fun h => ?_,fun h =>
    ⟨h.1,fun _ _ _ m mo ma mb => h.2 _ _ (move_scale p m mo ma mb)⟩⟩
  obtain ⟨a,ra,k,_⟩ := pair_value p x y
  suffices z=a from this.symm ▸ k
  apply p.axis_unique h.1 ra
  intro w rw
  rcases p.split rw with hw|nw
  · exact ⟨fun u => (hw _ (p.symmetric u)).elim,fun u => (hw _ (p.symmetric u)).elim⟩
  obtain ⟨_,_,m,ho,mo,mw⟩ := p.scale w rw nw
  obtain rfl := p.pin ho
  obtain ⟨b,mb⟩ := m.total y
  exact (h.2 _ _ _ m mo mw mb).trans (k.2 _ _ (move_scale p m mo mw mb)).symm

#print axioms ShiftAdd
#print axioms CentreMul
#print axioms ReadPair
#print axioms shift_add
#print axioms centre_mul
#print axioms read_pair
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
