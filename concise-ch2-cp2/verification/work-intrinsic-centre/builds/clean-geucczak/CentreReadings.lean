import CentreAction
import CentreRank
import CentreHermitian

/- Coordinates of an arbitrary returning table. No field, finite dimension
   or list of candidate geometries occurs in the input. -/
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

variable {d a' b' c' d' : X}

def FourReadings (Q : X → X → Prop) (e f i x a b c d : X) :=
  ∃ r t, Grid Q e f r t x ∧ Cartesian Q e f i r a b ∧ Cartesian Q e f i t c d

theorem four_readings_iff (h : CoordinateRecovery Q e f o i) (g : RowGraph Q e f o A) :
    FourReadings Q e f i x a b c d ↔
      ∃ r t, Grid Q e f r t x ∧ TableCoordinates A i r a b ∧ TableCoordinates A i t c d := by
  have l := (h.coordinates A g).reading
  exact exists_congr fun r => exists_congr fun t => and_congr Iff.rfl
    (and_congr (l r a b).symm (l t c d).symm)

theorem four_readings_rows (h : CoordinateRecovery Q e f o i)
    (u : FourReadings Q e f i x a b c d) (v : FourReadings Q e f i y a' b' c' d') :
    SameRow Q x y ↔ a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  have g := h.phase.1.geometry
  have p := g.spine
  obtain ⟨m,q⟩ := rigid_frame g (coordinate_iff.mpr h).2
  obtain ⟨r,t,gx,ab,cd⟩ := u
  obtain ⟨l,n,gy,ab',cd'⟩ := v
  constructor
  · intro row
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gx gy row
    obtain ⟨a1,b1⟩ := Cartesian.unique p m q ab ab'
    exact ⟨a1,b1,Cartesian.unique p m q cd cd'⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    obtain rfl := Cartesian.single p ab ab'
    obtain rfl := Cartesian.single p cd cd'
    exact p.labels gx gy

theorem four_readings_domain (h : CoordinateRecovery Q e f o i) :
    (∀ x, ∃ a b c d, FourReadings Q e f i x a b c d) ∧
    ∀ a b c d, (∃ x, FourReadings Q e f i x a b c d) ↔
      Adjoint Q e f a a ∧ Adjoint Q e f b b ∧ Adjoint Q e f c c ∧ Adjoint Q e f d d := by
  have g := h.phase.1.geometry
  have p := g.spine
  have frame := (coordinate_iff.mpr h).2
  obtain ⟨m,q⟩ := rigid_frame g frame
  constructor
  · intro x
    obtain ⟨_,_,gx⟩ := p.cover x
    obtain ⟨_,_,ab⟩ := cartesian_exists p m q gx.1
    obtain ⟨_,_,cd⟩ := cartesian_exists p m q gx.2.1
    exact ⟨_,_,_,_,_,_,gx,ab,cd⟩
  · intro a b c d
    constructor
    · rintro ⟨_,_,_,_,ab,cd⟩
      exact ⟨ab.realPart,ab.imagPart,cd.realPart,cd.imagPart⟩
    · rintro ⟨aa,bb,cc,dd⟩
      have ri : Radial Q e i := by
        obtain ⟨_,adj,_⟩ := q
        exact adj.radial
      obtain ⟨_,ab,_⟩ := cartesian_point p ri aa bb
      obtain ⟨_,cd,_⟩ := cartesian_point p ri cc dd
      obtain ⟨_,gx⟩ := p.incidence.make p.moves ab.radial cd.radial
      exact ⟨_,_,_,gx,ab,cd⟩

#print axioms FourReadings
#print axioms four_readings_iff
#print axioms four_readings_rows
#print axioms four_readings_domain
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
