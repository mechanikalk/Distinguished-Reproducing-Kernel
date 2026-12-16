import ReturnNextCubicUnique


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


/-- Repeat a single column match while advancing its two first
    inputs by the same paired symmetry. That symmetry is precisely
    one taking the reference to the current mutual output. -/
def nx_cubic_repeat (K : X → X → X → Prop) (e : X) :=
  ∀ x d M N, K x e d → K e x d → LinkedPair K M N → M e d →
    ∃ a s t u z w v, K a e s ∧ K e a t ∧ K s t u ∧ K d e u ∧
      M s z ∧ M d w ∧ K z t v ∧ K w e v

/-- All advanced matches at one live nonunit label have the right
    square. The simultaneous symmetry determines the second reading. -/
theorem nx_cubic_read (r : ReturnsAt K e f o) (m : LinkedPair K M N) (ed : M e d)
    (fd : Adjoint (Links K) e f d d) (nd : ¬ Origin (Links K) d) (ne : d≠e)
    (ae : K a e x) (ea : K e a y) (xy : K x y u) (de : K d e u)
    (xz : M x z) (dk : M d k) (zy : K z y v) (ke : K k e v) :
    Times (Links K) e f x x d := by
  have p := r.spine
  have pair := sc_pair_of (show Equivalent (Links K) (Links K) from fun _ _ => Iff.rfl) m
  have adj := Cycle.flip r ea ae
  have dx := sc_product p pair ed adj.1 xz
  have dd := sc_product p pair ed fd.1 dk
  obtain ⟨_,xx⟩ := p.product adj.1 adj.1
  obtain ⟨_,da⟩ := p.product fd.1 (product_axis xx)
  have zx := p.associate dx xx da
  have eq := nx_cubic_unique r fd nd ne xy de (line_pair p adj.1 adj xx)
    zy ke (line_pair p (product_axis dx) adj zx) da dd
  exact eq ▸ xx

theorem nx_cubic_build (r : ReturnsAt K e f o) (full : cl_full K) :
    nx_cubic_repeat K e := by
  intro b d M N be _ m ed
  have p := r.spine
  obtain ⟨a,x,y,ae,ea,xx⟩ := pp_root r (cl_history r full) be
  obtain ⟨u,xy,de⟩ := pp_square r ae ea xx
  obtain ⟨z,xz⟩ := m.1.1 x
  obtain ⟨k,dk⟩ := m.1.1 d
  obtain ⟨v,zy⟩ := Escape.table_value r z y
  have pair := sc_pair_of (show Equivalent (Links K) (Links K) from fun _ _ => Iff.rfl) m
  have adj := Cycle.flip r ea ae
  have dx := sc_product p pair ed adj.1 xz
  have dd := sc_product p pair ed (product_axis xx) dk
  have zx := p.associate dx xx dd
  exact ⟨a,x,y,u,z,k,v,ae,ea,xy,de,xz,dk,zy,Range.copy_entry r zy
    (line_pair p (product_axis dx) adj zx) (p.unit_pair (product_axis dd))⟩

theorem nx_cubic_repeat_iff (r : ReturnsAt K e f o) :
    nx_cubic_repeat K e ↔ cl_full K := by
  refine ⟨?_,nx_cubic_build r⟩
  intro test
  apply (sy_roots r).mp
  intro a fa
  obtain ⟨p,_,ab,ag⟩ := geometry r
  rcases p.split fa.1 with zero|na
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left (zero_axis p.origin)⟩
  obtain ⟨b,aa⟩ := p.product fa.1 fa.1
  obtain ⟨d,ba⟩ := p.product (product_axis aa) fa.1
  have mul := p.incidence.projective_times p.moves
  obtain ⟨x,xe⟩ := pp_emit r fa.1 (show Cube (Links K) e a d from
    ⟨b,(mul _ _ _).mpr aa,(mul _ _ _).mpr ba⟩)
  have fd := (fa.product p fa aa aa).product p fa ba (ab ba)
  have ex := (ag _ _ _).mpr (reverse_compact p ((ag _ _ _).mp xe) fd)
  have nd := p.product_nonzero (p.product_nonzero na na aa) na ba
  have op := Seed.moves p.incidence p.moves
  obtain ⟨h,dh⟩ := op.solve p.origin fd.1 (show Radial (Links K) e e from .inl rfl)
  rcases (show d=e ∨ d≠e from by
    rcases p.split ((p.incidence.projective_plus p.moves _ _ _).mpr dh).2.1 with z|nz
    · exact .inl (op.single p.origin (op.plus_zero fd.1 z) dh)
    right
    intro hd
    subst d
    exact nz ((op.cancel p.origin (op.plus_zero fd.1 p.origin) dh) ▸ p.origin)) with eq|ne
  · subst d
    exact cl_divide p ab fa.1 na aa ba (p.unit_left (.inl rfl))
  rcases (total_orbit r.datum p.unit).mp ((p.aligned_axis d).mpr fd.1) with eq|⟨M,N,m,ed⟩
  · exact (nd (eq.symm ▸ p.origin)).elim
  obtain ⟨_,_,_,_,_,_,_,ae,ea,st,de,sz,dw,zt,we⟩ := test x d M N xe ex m ed
  exact cl_divide p ab fa.1 na aa ba (nx_cubic_read r m ed fd nd ne ae ea st de sz dw zt we)

#print axioms nx_cubic_repeat
#print axioms nx_cubic_read
#print axioms nx_cubic_build
#print axioms nx_cubic_repeat_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
