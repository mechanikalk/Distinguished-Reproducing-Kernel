import RepeatInput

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

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Repeat
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

variable {C : X → Prop}

/- A reported point is determined by its comparisons, before
   constructing any coordinate chart or assuming row separation.
   If a second representative is possible, change the left endpoint,
   the right endpoint, or both. One of those changes forces equality. -/
theorem shown_pin (g : PathEquation K e f o C) (p : Report K e o v)
    (row : SameRow (Links K) v w) : w=v ∨ v=o := by
  obtain ⟨U,_,⟨a,b,l,h,q⟩,test⟩ := p
  have both (m : Left K e U o e v) (n : Partner K e v)
      (s : Links K v v)
      (u : ∀ a b, Left K e U o e a → Partner K e b → Links K a b → a=v ∨ b=v ∨ v=o) :
      w=v ∨ v=o := by
    have ww := (row w).mp (links_swap ((row v).mp s))
    rcases u w w (ActionFrame.left_row g m row) (ActionFrame.partner_row g n row) ww with r|r|r
    · exact .inl r
    · exact .inl r
    exact .inr r
  rcases test a b l h q with r|r|r
  · subst a
    rcases test w b (ActionFrame.left_row g l row) h ((row b).mp q) with k|k|k
    · exact .inl k
    · subst b
      exact both l h q test
    exact .inr k
  · subst b
    rcases test a w l (ActionFrame.partner_row g h row) (links_swap ((row a).mp (links_swap q))) with k|k|k
    · subst a
      exact both l h q test
    · exact .inl k
    exact .inr k
  exact .inr r

theorem axial_pin (h : Reports K e o) (g : PathEquation K e f o C)
    (vx : Aligned (Links K) e x) (row : SameRow (Links K) x y) : y=x := by
  rcases shown_pin g (at_axis h vx) row with eq|eq
  · exact eq
  subst x
  exact single_zero h (fun z q => (support h).1 z ((row z).mpr q))

theorem pinned (h : Reports K e o) (g : PathEquation K e f o C) :
    DistinctAxis (Links K) e := by
  intro x y rx row
  exact axial_pin h g ⟨x,rx,fun _ => Iff.rfl⟩ (fun z => (row z).symm)

/- The local test mentions only incident pairs. An isolated point
   has empty readings at both marks and so reflects to itself. -/
theorem each_point (h : Reports K e o) (t : LocalEdges K e f) (x : X) :
    ∃ y, ReflectsAt K e f x y := by
  rcases row_cases h x with z|⟨a,q⟩
  · have silent (u v : X) : Links K x u ↔ Links K x v :=
      ⟨fun g => (z _ g).elim,fun g => (z _ g).elim⟩
    exact ⟨x,fun _ _ _ _ _ _ _ => ⟨silent _ _,silent _ _⟩⟩
  obtain ⟨_,_,a,_,_⟩ := t x a q
  exact ⟨_,a⟩

/- A choice made at one edge cannot change the row measured at
   another edge, even if their other endpoints have no relation. -/
theorem row_glue (h : Reports K e o) (g : OrbitEquation K e f o)
    (t : LocalEdges K e f) (a : ReflectsAt K e f x y) (b : ReflectsAt K e f x z) :
    SameRow (Links K) y z := by
  obtain ⟨ho,_,cov,orient,ne⟩ := support h
  have cf := cover_at cov orient ho (fun _ => single_zero h) (EdgeTest.second_live t ne)
  have silent (v w : X) : Links K v o ↔ Links K w o :=
    ⟨fun q => (ho _ (links_swap q)).elim,fun q => (ho _ (links_swap q)).elim⟩
  have eq : PathEquation K e f o (JointStop K e f o) := g
  apply eq.joint
  · intro u ru
    rcases cov u ⟨_,ru,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,eu⟩
    · exact silent _ _
    obtain ⟨v,fv⟩ := m.1.1 f
    exact (a _ _ _ _ m eu fv).2.trans (b _ _ _ _ m eu fv).2.symm
  intro v rv
  rcases cf v ⟨_,rv,fun _ => Iff.rfl⟩ with rfl|⟨M,N,m,fv⟩
  · exact silent _ _
  obtain ⟨u,eu⟩ := m.1.1 e
  exact (a _ _ _ _ m eu fv).1.symm.trans (b _ _ _ _ m eu fv).1

theorem global_exchange (h : Reports K e o) (g : OrbitEquation K e f o)
    (t : LocalEdges K e f) : Bridge (Links K) (Links K) (ReflectsAt K e f) := by
  have forward {x y z w : X} (a : ReflectsAt K e f x y) (b : ReflectsAt K e f z w)
      (xz : Links K x z) : Links K y w := by
    obtain ⟨u,v,p,q,k⟩ := t x z xz
    exact links_swap ((row_glue h g t q b y).mp (links_swap ((row_glue h g t p a v).mp k)))
  refine ⟨each_point h t,?_,fun a b => ⟨forward a b,forward (reflect_symm a) (reflect_symm b)⟩⟩
  intro y
  obtain ⟨_,z⟩ := each_point h t y
  exact ⟨_,reflect_symm z⟩

theorem local_geometry (h : Reports K e o) (g : OrbitEquation K e f o)
    (t : LocalEdges K e f) : ReturnsAt K e f o := by
  obtain ⟨ho,c,cov,a,_⟩ := support h
  have eq : PathEquation K e f o (JointStop K e f o) := g
  have s := eq.productive.mp c.populated
  have axis := cov.axis_of_distinct (Repeat.pinned h eq)
  have b := global_exchange h g t
  have ef := mark_exchange b
  have sw : RawSwap K e f := ⟨_,coupled_reflection b,ef,reflect_symm ef⟩
  exact ⟨⟨s.constant_any ho a (fun x y z => (eq.read x y z).mpr),ho,axis,a,
    sw.lift eq (c.addresses eq)⟩,g⟩

#print axioms shown_pin
#print axioms axial_pin
#print axioms pinned
#print axioms each_point
#print axioms row_glue
#print axioms global_exchange
#print axioms local_geometry

end Repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
