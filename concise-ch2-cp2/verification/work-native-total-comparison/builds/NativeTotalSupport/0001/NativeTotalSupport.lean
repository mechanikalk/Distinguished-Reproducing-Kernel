import NativeTotalArithmetic

/-! Full supported membership can be tested on a single actual return. One motion of either measurement is enough for all of them. -/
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
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def JointSymmetry (K : X → X → X → Prop) (e f : X) :=
  ∃ g, ∀ L, OrbitMeasure K L → SightMotion L e f g

theorem orbit_simultaneous (m : ReturnsAt K e f o) :
    (∃ L, OrbitMeasure K L ∧ SightSymmetry L e f) ↔ JointSymmetry K e f := by
  have d := m.datum
  constructor
  · rintro ⟨_,v,s⟩
    obtain ⟨_,g⟩ := (sight_simultaneous (links_tests d)).mp ⟨_,(orbit_measure_at d).mp v,s⟩
    exact ⟨_,fun _ h => g _ ((orbit_measure_at d).mp h)⟩
  rintro ⟨_,g⟩
  have v : OrbitMeasure K (OrbitSpread K) := .inl (fun _ _ _ => Iff.rfl)
  exact ⟨_,v,_,g _ v⟩

theorem orbit_external (m : ReturnsAt K e f o) (a : Equivalent Q (Links K)) :
    OrbitMeasure K (Returned Q e f o) := by
  have d := m.datum
  have t := links_tests d
  have u := move_tests t a.reverse
  apply (orbit_measure_at d).mpr
  exact .inl fun x y z => ((pencil_values u).1 x y z).trans
    ((a.spread e true x y z).trans ((pencil_values t).1 x y z).symm)

theorem orbit_external_symmetry (m : ReturnsAt K e f o) (a : Equivalent Q (Links K)) :
    JointSymmetry K e f ↔ SightSymmetry (Returned Q e f o) e f :=
  ⟨fun ⟨_,g⟩ => ⟨_,g _ (orbit_external m a)⟩,
    fun s => (orbit_simultaneous m).mp ⟨_,orbit_external m a,s⟩⟩

def TotalSupport (Q : X → X → Prop) (e f o : X) :=
  (∃ K, ReturnsAt K e f o ∧ Equivalent Q (Links K) ∧ JointSymmetry K e f) ∧
    Continuity.Cover Q e ∧ Continuity.Filled Q e ∧ OneSource Q e

theorem total_support_iff : TotalSupport Q e f o ↔ SupportsGeometry Q e f o := by
  constructor
  · rintro ⟨⟨_,m,a,s⟩,t⟩
    have d := m.datum
    exact ⟨⟨_,datum_window d,datum_reflects d,fun x y => (a x y).trans (datum_links d x y)⟩,
      (orbit_external_symmetry m a).mp s,t⟩
  rintro ⟨⟨_,w,h,b⟩,s,t⟩
  have d := h.datum w
  have m := datum_returns_at d
  have a : Equivalent Q (Links _) := fun x y => (b x y).trans (datum_links d x y).symm
  exact ⟨⟨_,m,a,(orbit_external_symmetry m a).mpr s⟩,t⟩

theorem total_support_levels : SupportedSight Q e f i ∧ Direction.Sweep Q e ↔
    (∃ o, TotalSupport Q e f o) ∧ PhaseImage Q e i :=
  sight_levels.trans (and_congr (exists_congr fun _ => total_support_iff.symm) Iff.rfl)

theorem total_support_exists : (∃ j, SupportedSight Q e f j ∧ Direction.Sweep Q e) ↔
    ∃ o, TotalSupport Q e f o :=
  sight_exists.trans (exists_congr fun _ => total_support_iff.symm)

#print axioms JointSymmetry
#print axioms orbit_simultaneous
#print axioms orbit_external
#print axioms orbit_external_symmetry
#print axioms TotalSupport
#print axioms total_support_iff
#print axioms total_support_levels
#print axioms total_support_exists
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
