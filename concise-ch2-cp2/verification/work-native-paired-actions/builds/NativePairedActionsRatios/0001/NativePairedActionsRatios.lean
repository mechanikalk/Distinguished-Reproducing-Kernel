import NativePairedActionsBootstrap

/-! Read both ratios with the same paired motions and slides. The unit against a radial point supplies its adjoint. Keep the reciprocal on the right of the numerator. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable {K : X → X → X → Prop}

def ShiftedTest (K : X → X → X → Prop) (e f o x y z : X) :=
  ∃ a, Test K e o x y a ∧ ShiftBy (KernelEdges K) e f o e a z

def Ratios (K : X → X → X → Prop) (e f o x y q t : X) :=
  let H := ShiftedTest K e f o
  let T := Apply K e o
  ∃ d, (∃ u, H x x u ∧ ∃ v, H y y v ∧ T u v d) ∧
    ∃ r, T d r e ∧ ∃ a, H x y a ∧ ∃ b, Test K e o e a b ∧
      ∃ c, T a b c ∧ T c r t ∧ ShiftBy (KernelEdges K) e f o t q e

theorem Frame.shifted_test (d : Frame K e f o) (x y z : X) :
    ShiftedTest K e f o x y z ↔ Projective.form (KernelEdges K) e true x y z :=
  exists_congr fun a => and_congr d.test_iff
    ((shift_iff d.spine).trans (d.spine.incidence.projective_plus d.spine.moves _ _ _).symm)

theorem Sound.axial_test (d : Sound K e f o) (ra : Radial (KernelEdges K) e a) :
    Test K e o e a b ↔ Projective.star (KernelEdges K) e a b := by
  have p := d.spine
  apply d.1.1.test_iff.trans
  apply Iff.trans _ ((projective_star_iff p).trans (conjugate_iff p d.anchor)).symm
  constructor
  · intro g
    obtain ⟨_,j⟩ := adjoint_exists p ra
    exact pair_unique p (line_pair p (.inl rfl) j (p.unit_left j.1)) g ▸ j
  · exact fun j => line_pair p (.inl rfl) j (p.unit_left j.1)

theorem Sound.ratios (d : Sound K e f o) (x y q t : X) :
    Ratios K e f o x y q t ↔ Projective.metric (KernelEdges K) e true x y q t := by
  have h := d.1.1
  have mul {a b c} : Apply K e o a b c ↔ Projective.times (KernelEdges K) e a b c :=
    h.apply_iff.trans (d.spine.incidence.projective_times d.spine.moves _ _ _).symm
  have sub : ShiftBy (KernelEdges K) e f o t q e ↔ Projective.minus (KernelEdges K) e e t q :=
    (shift_iff d.spine).trans (d.spine.incidence.projective_plus d.spine.moves _ _ _).symm
  refine exists_congr fun _ => and_congr ?_ (exists_congr fun _ =>
    and_congr mul (exists_congr fun a => ?_))
  · exact exists_congr fun u => and_congr (h.shifted_test x x u)
      (exists_congr fun v => and_congr (h.shifted_test y y v) mul)
  · have tests (g : ShiftedTest K e f o x y a) (b : X) :
        Test K e o e a b ↔ Projective.star (KernelEdges K) e a b := by
      obtain ⟨_,_,s⟩ := g
      exact d.axial_test ((shift_iff d.spine).mp s).1
    have value {b : X} := exists_congr fun c =>
      and_congr (mul (a:=a) (b:=b) (c:=c)) (and_congr mul sub)
    constructor
    · rintro ⟨g,b,j,w⟩
      exact ⟨(h.shifted_test x y a).mp g,b,(tests g b).mp j,value.mp w⟩
    · rintro ⟨g,b,j,w⟩
      have s := (h.shifted_test x y a).mpr g
      exact ⟨s,b,(tests s b).mpr j,value.mpr w⟩

theorem Sound.distance (d : Sound K e f o) (x y q : X) :
    (∃ t, Ratios K e f o x y q t) ↔ ReadQ K x y q :=
  (exists_congr fun t => d.ratios x y q t).trans (d.readings.1 x y q).symm

theorem Sound.angle (d : Sound K e f o) (x y t : X) :
    (∃ q, Ratios K e f o x y q t) ↔ ReadS K x y t :=
  (exists_congr fun q => d.ratios x y q t).trans (d.readings.2 x y t).symm

#print axioms ShiftedTest
#print axioms Ratios
#print axioms Frame.shifted_test
#print axioms Sound.axial_test
#print axioms Sound.ratios
#print axioms Sound.distance
#print axioms Sound.angle
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
