import ReturnEdgeContact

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

/-- The reference is in motion. The same marked label is
    fixed by the chosen turns, with no condition on its row. -/
def er_seed (Q : X → X → Prop) (e o : X) :=
  (∀ x y, Q x y → Q y x) ∧ (∃ M, ex_shift Q e o M ∧ ¬ M e e) ∧
    (∀ x, ∃ y D, sc_turn Q D ∧ D o o ∧ D x y ∧ Aligned Q e y) ∧ er_answers Q e o

theorem er_seed_live (g : er_seed Q e o) : ¬ Origin Q e ∧ e≠o := by
  obtain ⟨_,m,u⟩ := g.2.1
  exact ⟨ex_live_e g.1 m,fun eq => u (eq ▸ m.2.1)⟩

theorem er_seed_contact (g : er_seed Q e o) : er_contact Q e e e :=
  (((g.2.2.2 e e (.inl rfl) (.inl rfl)).resolve_left (er_seed_live g).2).resolve_left
    (er_seed_live g).2)

theorem er_seed_all (g : er_seed Q e o) (x : X) : Aligned Q x o := by
  have axis := er_axis_of g.2.2.2
  obtain ⟨sy,_,turn,_⟩ := g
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
theorem er_seed_row (g : er_seed Q e o) (ok : Q o k) (xk : Q x k) :
    SameRow Q x o := by
  obtain ⟨t,r,row⟩ := er_seed_all g x
  obtain rfl := r.resolve_right (fun n => n ⟨k,xk,(row k).mpr ok⟩)
  exact row


/-- The last transition reaching the reference supplies a live
    label whose direction the reference misses. No previously
    witnessed transverse contact of the shift is used. -/
theorem er_seed_rich (g : er_seed Q e o) :
    ¬ (∀ x y, Q e x → Q e y → SameRow Q x y) := by
  intro pin
  have sy := g.1
  obtain ⟨_,_,_,_,_,u,_,w,_,_,_,_,walk,sw,wt,pinw,_⟩ := er_seed_contact g
  have we := pinw _ sw wt
  obtain ⟨_,r,_⟩ := rb_trace walk
  obtain ⟨f,_,q,_⟩ := er_last (sc_layer r) (er_seed_live g).1 (we ▸ sw)
  have entry : Q e u := we ▸ wt
  apply q u _ entry
  right
  rintro ⟨k,fk,uk⟩
  obtain ⟨t,D,d,oo,kt,a,ra,r⟩ := g.2.2.1 k
  have br := ev_bridge sy d
  rcases er_axis_of g.2.2.2 a ra with eq|⟨⟨_,_,p,ea⟩,_⟩
  · subst a
    have ko : SameRow Q k o :=
      (ir_push_row br kt oo).mpr (fun z => (r z).symm)
    have eo := er_seed_row g ((ko u).mp (sy _ _ uk)) entry
    exact q f (.inl rfl) ((eo f).mpr ((ko f).mp (sy _ _ fk)))
  obtain ⟨x,ex⟩ := br.left f
  obtain ⟨y,uy⟩ := br.left u
  have xy := lm_anchor_neighbors sy p ea pin x y
    ((r x).mpr ((br.edge kt ex).mp (sy _ _ fk))) ((r y).mpr ((br.edge kt uy).mp (sy _ _ uk)))
  have row := (ir_push_row br ex uy).mpr xy
  exact q f (.inl rfl) (sy _ _ ((row e).mpr (sy _ _ entry)))

theorem er_seed_off (g : er_seed Q e o) (p : sc_pair Q M N) (ea : M e a) : ¬ Q o a := by
  intro hit
  apply er_seed_rich g
  apply lm_anchor_neighbors g.1 (rb_shift_back p) ea
  intro x y ax ay t
  exact (er_seed_row g hit (g.1 _ _ ax) t).trans (er_seed_row g hit (g.1 _ _ ay) t).symm

/-- If the mark had a loop, its own projection on the reference
    direction would identify its entire row. The shift transfers this
    property to the reference, collapsing its neighboring rows. -/
theorem er_seed_loop (g : er_seed Q e o) : ¬ Q o o := by
  intro loop
  have sy := g.1
  obtain ⟨M,m,_⟩ := g.2.1
  have off := er_seed_off g (sc_refl Q) (rfl : e=e)
  obtain ⟨t,rt,et⟩ := (m.2.2 o e m.2.1).resolve_left off
  obtain ⟨⟨P,S,p,e_t⟩,_⟩ := (er_axis_of g.2.2.2 t rt).resolve_left (fun eq => off (eq ▸ sy _ _ et))
  have pin {x} (tx : Q t x) : SameRow Q x e := by
    have same := rb_shift_meet sy (sy _ _ tx) et
    have xe : Same Q e x e := by
      intro w rw
      have we : Aligned Q w e := total_aligned_flip ⟨_,rw,fun _ => Iff.rfl⟩
      exact fj_probe sy same (total_aligned_flip ((p.1.2.2 e_t w).mp we))
    obtain ⟨b,bx⟩ := m.1.onto x
    have bo := (m.1.compare (fun z => z t et) bx m.2.1).mpr xe
    have hit := (fj_probe sy bo (er_seed_all g e)).mpr loop
    exact dc_parallel_row sy m.1 bx m.2.1 (er_seed_row g loop hit)
  apply er_seed_rich g
  apply lm_anchor_neighbors sy (rb_shift_back p) e_t
  exact fun _ _ tx ty z => (pin tx z).trans (pin ty z).symm

theorem er_seed_origin (g : er_seed Q e o) : Origin Q o := by
  intro x ox
  obtain ⟨y,_,d,oo,xy,a,ra,r⟩ := g.2.2.1 x
  have oa := g.1 _ _ ((r o).mpr ((ev_bridge g.1 d).edge xy oo |>.mp (g.1 _ _ ox)))
  rcases er_axis_of g.2.2.2 a ra with eq|⟨⟨_,_,p,m⟩,_⟩
  · exact er_seed_loop g (eq ▸ oa)
  exact er_seed_off g p m oa

#print axioms er_seed
#print axioms er_seed_live
#print axioms er_seed_contact
#print axioms er_seed_all
#print axioms er_seed_row
#print axioms er_seed_rich
#print axioms er_seed_off
#print axioms er_seed_loop
#print axioms er_seed_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
