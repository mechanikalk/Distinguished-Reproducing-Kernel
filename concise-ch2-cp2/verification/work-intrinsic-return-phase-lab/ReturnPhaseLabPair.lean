import ReturnPhaseLabRead

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

/-- Before the test, the base supplies a motion with distinct
forward and reverse-mate images of e. -/
theorem phl_witness (g : uc_base Q e o G) :
    ∃ P J i j, sc_pair Q P J ∧ P e i ∧ J j e ∧ ¬ SameRow Q i j := by
  obtain ⟨Y,R,F,E,I,O,d,sep,_,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨n,neg⟩ := (Seed.moves p.incidence p.moves).solve p.origin
    (show Radial R E E from .inl rfl) (zero_axis p.origin)
  obtain ⟨r,sq⟩ := uc_roots g d de dz sep p
    ((p.incidence.projective_plus p.moves _ _ _).mpr neg).2.1
  obtain ⟨i,di,_,ri⟩ := d.flip.ray de (product_axes sq).1
  rcases ct_partner (uc_initial g) ri with rfl|⟨P,J,h,ei⟩
  · obtain rfl := sep _ _ (d.same_row di dz)
    exact (phl_nonreal p neg sq (adjoint_zero p) rfl).elim
  obtain ⟨j,je⟩ := h.2.1.2.1 e
  obtain ⟨s,dj⟩ := d.left j
  have ij : Adjoint R E I r s := rs_adjoint p anc (ir_pair d h)
    ⟨_,_,de,di,ei⟩ ⟨_,_,dj,de,je⟩
  exact ⟨P,J,i,j,h,ei,je,fun row =>
    phl_nonreal p neg sq ij (sep _ _ ((ir_push_row d di dj).mp row))⟩

/-- The polarity change preserves every paired action. The centrality
of the switching sign is supplied by the pre-test base. -/
theorem phl_pair (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o G) :
    sc_pair Q H J ↔ sc_pair (ProbeHit Q D) H J := by
  have col {a b : X} (row : SameRow (ProbeHit Q D) a b) (u : X) : Q u a ↔ Q u b := by
    have r := (lm_twist_row sym d).mp row
    exact ⟨fun h => sym _ _ ((r u).mp (sym _ _ h)),fun h => sym _ _ ((r u).mpr (sym _ _ h))⟩
  have key {V : X → X → Prop} (m : sc_pair (ProbeHit Q D) J V) :
      rs_natural (ProbeHit Q D) D J :=
    fun a b c k => uc_central g (uc_column sym d)
      (fun _ _ _ xy yz => uc_twice sym d g.1 xy yz) m a b c k
  constructor
  · intro h
    have t := sc_swap sym h
    have s := sc_join (sc_join d t) (rb_shift_back d)
    have a : sc_pair (ProbeHit Q D) J (Chain (Chain D H) (Reverse D)) := by
      refine ⟨(uc_column_line sym d).mp t.1,(uc_column_line sym d).mp s.2.1,?_⟩
      rintro x y u v xu ⟨j,⟨i,yi,ij⟩,vj⟩
      exact (rb_hit sym d yi x).trans ((t.2.2 xu ij).trans (rb_hit sym d vj u).symm)
    refine ⟨(uc_column_line sym d).mp h.1,a.1,?_⟩
    intro x y u v xu yv
    obtain ⟨i,yi⟩ := d.1.1 y
    obtain ⟨j,vj⟩ := d.1.1 v
    obtain ⟨k,ik⟩ := h.2.1.1 i
    exact (rb_hit sym d yi x).trans ((h.2.2 xu ik).trans
      ((col (key a yi yv vj ik) u).symm.trans (rb_hit sym d vj u).symm))
  intro h
  refine ⟨(uc_column_line sym d).mpr h.1,(uc_column_line sym d).mpr h.2.1,?_⟩
  intro x y u v xu yv
  obtain ⟨i,iy⟩ := d.1.2.1 y
  obtain ⟨j,ij⟩ := h.2.1.1 i
  obtain ⟨k,jk⟩ := d.1.1 j
  exact (rb_hit sym d iy x).symm.trans ((h.2.2 xu ij).trans
    ((rb_hit sym d jk u).trans (col (key (sc_swap g.1 h) iy ij jk yv) u)))

theorem phl_preserved (sym : ∀ x y, Q x y → Q y x)
    (d : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o G) :
    phl_read Q e P ↔ phl_read (ProbeHit Q D) e P := by
  constructor
  · intro h A B m
    obtain ⟨u,v,a,b,row⟩ := h A B ((phl_pair sym d g).mpr m)
    exact ⟨u,v,a,b,(lm_twist_row sym d).mpr row⟩
  intro h A B m
  obtain ⟨u,v,a,b,row⟩ := h A B ((phl_pair sym d g).mp m)
  exact ⟨u,v,a,b,(lm_twist_row sym d).mp row⟩

#print axioms phl_witness
#print axioms phl_pair
#print axioms phl_preserved
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
