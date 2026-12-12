import NativeReplayGround
import NativeReplayCompare

/-! Even the bounds, code comparisons and tolerance questions in the
sequence conditions can be read by the point diagrams. -/
set_option genInjectivity false
set_option maxHeartbeats 1800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Plus Times Conjugate Radial)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def PointRapid (Q : X → X → Prop) (e f i : X) (u : Nat → X) :=
  ∃ c : Nat → GaussianCode, (∀ n, PointEncoded Q e f i (c n) (u n)) ∧
    ∀ n r s, PointNatLE Q e f n r → PointNatLE Q e f n s → PointNear Q e f (c r) (c s) n

def PointRapidTo (Q : X → X → Prop) (e f i : X) (u : Nat → X) (x : X) :=
  PointRapid Q e f i u ∧ PointTends Q e f i u x

def PointGraph (Q : X → X → Prop) (e f i : X) (T : X → X → X → Prop) :=
  ∀ {u v w x y z}, PointRapidTo Q e f i u x → PointRapidTo Q e f i v y →
    PointRapidTo Q e f i w z → (∀ n, T (u n) (v n) (w n)) → T x y z

def PointReached (Q : X → X → Prop) (e f i x : X) :=
  ∃ u, PointRapidTo Q e f i u x

structure PointTests (Q : X → X → Prop) (e f i : X) : Prop where
  finish : ∀ {u}, PointRapid Q e f i u → ∃ x, PointTends Q e f i u x
  plus : PointGraph Q e f i (Plus Q e f)
  times : PointGraph Q e f i (Times Q e f)
  conjugate : ∀ {u v x y}, PointRapidTo Q e f i u x → PointRapidTo Q e f i v y →
    (∀ n, Conjugate Q e f (u n) (v n)) → Conjugate Q e f x y
  hit : ∀ x y, Radial Q e x → Radial Q e y → Q x y →
    PointReached Q e f i x ∨ PointReached Q e f i y

namespace CodeAgreement
variable (h : CodeAgreement Q e f)
include h

theorem rapid (i : X) (u : Nat → X) : PointRapid Q e f i u ↔ Rapid Q e f i u := by
  simp only [PointRapid,Rapid,h.encoded,h.le,h.near]

theorem arrival (i : X) (u : Nat → X) (x : X) :
    PointRapidTo Q e f i u x ↔ RapidTo Q e f i u x :=
  and_congr (h.rapid i u) (h.tends i u x)

theorem graph (i : X) (T : X → X → X → Prop) : PointGraph Q e f i T ↔ RapidGraph Q e f i T := by
  simp only [PointGraph,RapidGraph,h.arrival]

theorem reached (i x : X) : PointReached Q e f i x ↔ Reached Q e f i x := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨_,((h.arrival _ _ _).mp hu).drawsTo⟩
  · rintro ⟨u,hu⟩
    obtain ⟨φ,hφ,hfast⟩ := hu.1.rapid_subsequence
    exact ⟨_,(h.arrival _ _ _).mpr ⟨hfast,hu.2.skip φ hφ⟩⟩

theorem tests (i : X) : PointTests Q e f i ↔ RapidTests Q e f i ∧ MeetsEdges Q e f i := by
  constructor
  · intro d
    refine ⟨⟨?_,(h.graph _ _).mp d.plus,(h.graph _ _).mp d.times,?_⟩,?_⟩
    · intro u hu
      obtain ⟨x,hx⟩ := d.finish ((h.rapid _ _).mpr hu)
      exact ⟨x,(h.tends _ _ _).mp hx⟩
    · intro u v x y hx hy
      exact d.conjugate ((h.arrival _ _ _).mpr hx) ((h.arrival _ _ _).mpr hy)
    · intro x y hx hy he
      exact (d.hit _ _ hx hy he).imp (h.reached _ _).mp (h.reached _ _).mp
  · rintro ⟨r,m⟩
    refine ⟨?_,(h.graph _ _).mpr r.plus,(h.graph _ _).mpr r.times,?_,?_⟩
    · intro u hu
      obtain ⟨x,hx⟩ := r.finish ((h.rapid _ _).mp hu)
      exact ⟨x,(h.tends _ _ _).mpr hx⟩
    · intro u v x y hx hy
      exact r.conjugate ((h.arrival _ _ _).mp hx) ((h.arrival _ _ _).mp hy)
    · intro x y hx hy he
      exact (m _ _ hx hy he).imp (h.reached _ _).mpr (h.reached _ _).mpr

end CodeAgreement

#print axioms PointTests
#print axioms CodeAgreement.tests
end Concise.NativeIncidenceDiagram
