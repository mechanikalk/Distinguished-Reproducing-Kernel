import CentreAligned
import CentreCommute
import CentreTwice

/- Intrinsic characterization of the centre and its involutions.
   The origin and unit enter the proof through a source. The predicates
   on motions inspect only the table and equality of its incidence rows. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

theorem central_iff_parallel (s : OrbitSource K e f o) :
    CentralMotion K D ↔ Bridge (Links K) (Links K) D ∧ Generation.Parallel (Links K) D :=
  ⟨fun h => ⟨Transport.links h.1,central_parallel s h⟩,
    fun h => parallel_central s h.1 h.2⟩

theorem central_identity (K : X → X → X → Prop) : CentralMotion K Eq := by
  refine ⟨⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩,?_⟩,?_⟩
  · rintro _ _ _ _ rfl rfl _
    exact Iff.rfl
  · rintro M m x _ v a _ rfl xv xa rfl
    exact (Transport.links m).same_row xa xv

theorem halfturn_bridge (p : Spine Q e f o) : Bridge Q Q (HalfTurn Q) := by
  have t := (half_turn p).1
  exact ⟨t.total,t.onto,fun a b =>
    (negate_bridge p).edge ((half_iff p _ _).mp a) ((half_iff p _ _).mp b)⟩

theorem central_opposite (s : OrbitSource K e f o) :
    CentralMotion K (HalfTurn (Links K)) ∧ SquaresTo K (HalfTurn (Links K)) Eq ∧
    ¬ (∀ x y, HalfTurn (Links K) x y → SameRow (Links K) x y) := by
  have p := s.site.2.2
  have t := half_turn p
  refine ⟨parallel_central s (halfturn_bridge p) t.1,?_,t.2.2.2⟩
  rintro x y z _ a b rfl w
  exact (t.2.2.1 x y z a b w).symm

theorem central_involution (s : OrbitSource K e f o) (h : CentralMotion K H)
    (iv : SquaresTo K H Eq) :
    (∀ {x y}, H x y → SameRow (Links K) x y) ∨
      (∀ {x y}, H x y → HalfTurn (Links K) x y) :=
  parallel_involution s.site.2.2 (central_parallel s h)
    (s.site.2.2.bridge_pin (Transport.links h.1)) (fun a b => iv a b rfl)

theorem central_image (s : OrbitSource K e f o) (x : X) :
    PhaseImage (Links K) e x ↔
      ∃ D, CentralMotion K D ∧ SquaresTo K D (HalfTurn (Links K)) ∧ D e x := by
  have p := s.site.2.2
  constructor
  · rintro ⟨D,b,r,de,y,dx,t⟩
    have m := phase_parallel p b r
    refine ⟨D,parallel_central s b m,?_,de⟩
    intro a b' c w l k hw
    exact (halfturn_bridge p).same_row (parallel_twice p m (p.bridge_pin b) de dx t l k) hw
  · rintro ⟨D,h,g,de⟩
    obtain ⟨b,m⟩ := (central_iff_parallel s).mp h
    have z := p.bridge_pin b
    have rx := p.parallel_axis m z (.inl rfl) de
    have nx : ¬ Origin (Links K) x := fun hx => p.unit ((b.origin de).mpr hx)
    obtain ⟨y,dx⟩ := b.left x
    obtain ⟨w,hw⟩ := (halfturn_bridge p).left e
    have eq := p.axis (half_axis p hw) (g de dx hw)
    have ry := (p.pencil rx nx y).mpr (p.parallel_axis m z rx dx)
    exact ⟨_,phase_radial p m z b,fun a => a.1,⟨rx,_,de,fun _ => Iff.rfl⟩,
      y,⟨ry,_,dx,fun _ => Iff.rfl⟩,eq.symm ▸ hw⟩

theorem centre_roots_iff (s : OrbitSource K e f o) :
    CentreRoots K ↔ PhaseTests (Links K) e f o := by
  constructor
  · intro roots
    obtain ⟨h,sq,_⟩ := central_opposite s
    obtain ⟨D,d,g⟩ := roots _ h sq
    obtain ⟨x,dx⟩ := d.1.1 e
    have j := (central_image s x).mpr ⟨D,d,g,dx⟩
    have v := s.diagonal.tests
    have p := v.1.geometry
    exact phase_tests_iff.mpr ⟨v,x,phase_generator p.spine p.anchor
      ((phase_image_iff p.spine p.anchor).mp j)⟩
  · intro t H h sq
    rcases central_involution s h sq with stay|turn
    · refine ⟨Eq,central_identity K,?_⟩
      rintro x _ _ w rfl rfl hw
      exact stay hw
    · obtain ⟨i,_,u,_⟩ := t.2.2
      obtain ⟨D,d,r,_⟩ := (central_image s i).mp u
      exact ⟨D,d,fun {_ _ _ _} a b w => r a b (turn w)⟩

#print axioms central_iff_parallel
#print axioms central_identity
#print axioms halfturn_bridge
#print axioms central_opposite
#print axioms central_involution
#print axioms central_image
#print axioms centre_roots_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
