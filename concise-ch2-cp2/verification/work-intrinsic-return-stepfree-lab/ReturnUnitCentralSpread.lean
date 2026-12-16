import ReturnUnitCentralContact

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

/-- The empty row is forced by its stabilizer. The transverse
    reflection and the exchange of axes suffice. -/
theorem mg_central_origin (s : Start Q e f o) (c : mg_central Q e M)
    (m : M o y) : y=o := by
  have p := s.1.spine
  have r := mg_central_axis p c (zero_axis p.origin) m
  obtain ⟨D,d,_,fe⟩ := probe_exchange p
  have g := probe_bridge d
  have oo := p.bridge_pin g
  obtain ⟨v,yv⟩ := d.1 y
  have low := g.same fe oo yv ((p.low y).mp r)
  have row := c D ((probe_symmetry_iff p).mp d) m oo yv m
  exact p.silent r (fun t rt => (low t rt).trans (row t))

/-- Move once along a contact. Two forward readings agreeing on
    the first endpoint agree on the second, since the second
    endpoint has moved on its own line. -/
theorem mg_central_neighbor (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (h : mg_central_contacts Q M) (d : sc_pair Q D N)
    (m : M x a) (r : D x b) (same : SameRow Q a b) (hit : Q x y)
    (n : M y u) (t : N y v) : SameRow Q u v := by
  have p := s.1.spine
  have ny : ¬ Origin Q y := fun z => z x (p.symmetric hit)
  have l := (d.2.1.2.2 t u).mp (total_aligned_flip (mg_central_aligned s all c ny n))
  exact ge_touch l (p.symmetric ((same u).mp (h m n hit))) (p.symmetric ((d.2.2 r t).mp hit))

/-- Two contacts carry agreement to every point off the initial
    direction. No inverse or surjectivity of M appears. -/
theorem mg_central_across (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (h : mg_central_contacts Q M) (d : sc_pair Q D N)
    (m : M x a) (r : D x b) (same : SameRow Q a b)
    (n : M y u) (t : D y v) (off : ¬ Radial Q x y) : SameRow Q u v := by
  have p := s.1.spine
  rcases mi_surj_row_dec p u v with yes|no
  · exact yes
  apply False.elim
  apply off
  right
  rintro ⟨k,xk,yk⟩
  obtain ⟨l,mk⟩ := all k
  obtain ⟨w,nk⟩ := d.2.1.1 k
  have row := mg_central_neighbor s all c h d m r same xk mk nk
  exact no (mg_central_neighbor s all c h (sc_swap (fun _ _ => p.symmetric) d)
    mk nk row (p.symmetric yk) n t)

/-- Comparison with the paired action taking the reference to its
    image propagates first to the second axis, then back to the
    entire first axis. -/
theorem mg_central_match (s : Start Q e f o) (all : ∀ x, ∃ y, M x y)
    (c : mg_central Q e M) (h : mg_central_contacts Q M) (d : sc_pair Q D N)
    (m : M e a) (r : D e a) (nx : ¬ Origin Q x) (n : M x u) (t : D x v) :
    SameRow Q u v := by
  have p := s.1.spine
  have off : ¬ Radial Q e f := fun rf => p.upright ((p.silent rf p.high).symm ▸ p.origin)
  have spread {y i j} (b : M y i) (z : D y j) (l : ¬ Radial Q e y) :=
    mg_central_across s all c h d m r (fun _ => Iff.rfl) b z l
  rcases pj_decide p p.unit x with k|k
  · have rx := (p.aligned_axis x).mp k
    obtain ⟨_,mf⟩ := all f
    obtain ⟨_,df⟩ := d.1.1 f
    exact mg_central_across s all c h d mf df (spread mf df off) n t
      (fun rfx => off ((p.pencil rx nx f).mp (swap_radial rfx)))
  exact spread n t (fun g => k ⟨x,g,fun _ => Iff.rfl⟩)

#print axioms mg_central_origin
#print axioms mg_central_neighbor
#print axioms mg_central_across
#print axioms mg_central_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
