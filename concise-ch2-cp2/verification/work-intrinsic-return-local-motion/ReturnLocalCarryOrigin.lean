import ReturnLocalCarry
import ReturnLocalQuiet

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

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}
variable {α β γ δ ε ζ : (X → Prop) × (X → Prop)}

/-- The chosen turns all leave the same mark in place. No silence
    or absence of contacts is stipulated at that mark. -/
def lm_anchored (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ (∃ M, tr_step Q e o M) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ pj_axis Q e o

/-- The fixed mark is aligned with every point. -/
theorem lm_anchor_all (g : lm_anchored Q e o) (x : X) : Aligned Q x o := by
  obtain ⟨sy,_,turn,axis⟩ := g
  obtain ⟨_,_,d,oo,oy,t,rt,row⟩ := turn o
  have eo : Aligned Q e o :=
    ⟨t,rt,fun k => (row k).trans ((ev_bridge sy d).same_row oy oo k)⟩
  obtain ⟨y,D,d,oo,xy,a,ra,r⟩ := turn x
  apply total_aligned_flip
  apply (ir_aligned (ev_bridge sy d) oo xy).mpr
  have oa : Aligned Q o a := by
    rcases axis a ra with eq|⟨⟨_,_,p,m⟩,_⟩
    · subst a
      exact ⟨o,.inl rfl,fun _ => Iff.rfl⟩
    exact (p.1.2.2 m o).mp (total_aligned_flip eo)
  obtain ⟨b,rb,u⟩ := oa
  exact ⟨b,rb,fun k => (u k).trans (r k)⟩

/-- A common contact with the mark identifies its entire row. -/
theorem lm_anchor_row (g : lm_anchored Q e o) (ok : Q o k) (xk : Q x k) :
    SameRow Q x o := by
  obtain ⟨t,r,row⟩ := lm_anchor_all g x
  obtain rfl := r.resolve_right (fun n => n ⟨k,xk,(row k).mpr ok⟩)
  exact row

theorem lm_anchor_neighbors (sy : ∀ x y, Q x y → Q y x) (p : sc_pair Q M N) (ea : M e a)
    (pin : ∀ i j, Q e i → Q e j → SameRow Q i j) :
    ∀ x y, Q a x → Q a y → SameRow Q x y := by
  intro x y ax ay
  obtain ⟨i,ix⟩ := p.2.1.2.1 x
  obtain ⟨j,jy⟩ := p.2.1.2.1 y
  exact (ge_rows (sc_swap sy p) ix jy).mp
    (pin i j ((p.2.2 ea ix).mpr ax) ((p.2.2 ea jy).mpr ay))

/-- If the reference had only one neighboring row then every point
    away from the fixed mark would have the same restriction. The
    transverse contact supplied by the shift rules this out. -/
theorem lm_anchor_rich (g : lm_anchored Q e o) :
    ¬ (∀ x y, Q e x → Q e y → SameRow Q x y) := by
  intro pin
  have sy := g.1
  obtain ⟨_,m⟩ := g.2.1
  obtain ⟨f,u,_,q,_,uf,_⟩ := m.2.2.1
  apply q u _ (sy _ _ uf)
  right
  rintro ⟨k,ek,uk⟩
  obtain ⟨t,D,d,oo,kt,a,ra,r⟩ := g.2.2.1 k
  have br := ev_bridge sy d
  rcases g.2.2.2 a ra with eq|⟨⟨_,_,p,ea⟩,_⟩
  · subst a
    have ko : SameRow Q k o :=
      (ir_push_row br kt oo).mpr (fun z => (r z).symm)
    have fo := lm_anchor_row g ((ko u).mp (sy _ _ uk)) (sy _ _ uf)
    exact q e (.inl rfl) ((fo e).mpr ((ko e).mp (sy _ _ ek)))
  obtain ⟨x,ex⟩ := br.left e
  obtain ⟨y,uy⟩ := br.left u
  have xy := lm_anchor_neighbors sy p ea pin x y
    ((r x).mpr ((br.edge kt ex).mp (sy _ _ ek))) ((r y).mpr ((br.edge kt uy).mp (sy _ _ uk)))
  have row := (ir_push_row br ex uy).mpr xy
  exact q e (.inl rfl) (sy _ _ ((row f).mpr uf))

theorem lm_anchor_off (g : lm_anchored Q e o) (p : sc_pair Q M N) (ea : M e a) : ¬ Q o a := by
  intro hit
  apply lm_anchor_rich g
  apply lm_anchor_neighbors g.1 (rb_shift_back p) ea
  intro x y ax ay t
  exact (lm_anchor_row g hit (g.1 _ _ ax) t).trans (lm_anchor_row g hit (g.1 _ _ ay) t).symm

/-- If the mark had a loop, its own projection on the reference
    direction would identify its entire row. The shift transfers this
    property to the reference, collapsing its neighboring rows. -/
theorem lm_anchor_loop (g : lm_anchored Q e o) : ¬ Q o o := by
  intro loop
  have sy := g.1
  obtain ⟨M,m⟩ := g.2.1
  have off := lm_anchor_off g (sc_refl Q) (rfl : e=e)
  obtain ⟨t,rt,et⟩ := (m.2.2.2 o e m.2.1).resolve_left off
  obtain ⟨⟨P,S,p,e_t⟩,_⟩ := (g.2.2.2 t rt).resolve_left (fun eq => off (eq ▸ sy _ _ et))
  have pin {x} (tx : Q t x) : SameRow Q x e := by
    have same := rb_shift_meet sy (sy _ _ tx) et
    have xe : Same Q e x e := by
      intro w rw
      have we : Aligned Q w e := total_aligned_flip ⟨_,rw,fun _ => Iff.rfl⟩
      exact fj_probe sy same (total_aligned_flip ((p.1.2.2 e_t w).mp we))
    obtain ⟨b,bx⟩ := m.1.onto x
    have bo := (m.1.compare (fun z => z t et) bx m.2.1).mpr xe
    have hit := (fj_probe sy bo (lm_anchor_all g e)).mpr loop
    exact dc_parallel_row sy m.1 bx m.2.1 (lm_anchor_row g loop hit)
  apply lm_anchor_rich g
  apply lm_anchor_neighbors sy (rb_shift_back p) e_t
  exact fun _ _ tx ty z => (pin tx z).trans (pin ty z).symm

theorem lm_anchor_origin (g : lm_anchored Q e o) : Origin Q o := by
  intro x ox
  obtain ⟨y,_,d,oo,xy,a,ra,r⟩ := g.2.2.1 x
  have oa := g.1 _ _ ((r o).mpr ((ev_bridge g.1 d).edge xy oo |>.mp (g.1 _ _ ox)))
  rcases g.2.2.2 a ra with eq|⟨⟨_,_,p,m⟩,_⟩
  · exact lm_anchor_loop g (eq ▸ oa)
  exact lm_anchor_off g p m oa

theorem lm_anchor_iff : lm_anchored Q e o ↔ lm_base Q e o := by
  constructor
  · intro g
    refine ⟨g.1,lm_anchor_origin g,g.2.1,?_,g.2.2.2⟩
    intro x
    obtain ⟨y,D,d,_,xy,a⟩ := g.2.2.1 x
    exact ⟨y,D,d,xy,a⟩
  intro g
  refine ⟨g.1,g.2.2.1,?_,g.2.2.2.2⟩
  intro x
  obtain ⟨y,D,d,xy,a⟩ := g.2.2.2.1 x
  obtain ⟨b,ob⟩ := d.1 o
  have bz := ((ev_bridge g.1 d).origin ob).mp g.2.1
  have eq : b = o := lm_axis_distinct g (zero_axis g.2.1)
    (fun k => ⟨fun h => (bz k h).elim,fun h => (g.2.1 k h).elim⟩)
  exact ⟨y,D,d,eq ▸ ob,xy,a⟩

theorem lm_anchored_iff :
    lm_anchored Q e o ∧ lm_support Q e ↔ lm_base Q e o ∧ lm_support Q e :=
  and_congr lm_anchor_iff Iff.rfl

#print axioms lm_anchored
#print axioms lm_anchor_all
#print axioms lm_anchor_row
#print axioms lm_anchor_neighbors
#print axioms lm_anchor_rich
#print axioms lm_anchor_off
#print axioms lm_anchor_loop
#print axioms lm_anchor_origin
#print axioms lm_anchor_iff
#print axioms lm_anchored_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
