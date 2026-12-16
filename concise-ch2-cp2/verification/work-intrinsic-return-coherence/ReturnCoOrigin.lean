import ReturnCoAxis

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

variable {M₀ : X → X → Prop}

theorem co_id (g : co_process Q e o M₀) : co_trials Q e o Eq :=
  g.2.2.2.2.2 _ (sc_refl Q)

theorem co_ne (g : co_process Q e o M₀) : e≠o :=
  fun eq => er_never g.1 g.2.1.1 g.2.2.1 e (.inl rfl) (eq ▸ g.2.1.2.1)

theorem co_all (g : co_process Q e o M₀) (x : X) : Aligned Q x o :=
  co_common (co_axis (co_id g)) g.2.2.2.1 x

theorem co_rotate (g : co_process Q e o M₀) (x : X) :
    ∃ y D, Bridge Q Q D ∧ D o o ∧ D x y ∧ Aligned Q e y := by
  obtain ⟨y,D,d,xy,ey⟩ := g.2.2.2.2.1.1 x
  obtain ⟨z,oz⟩ := d.left o
  exact ⟨y,D,d,co_fixed g.1 (co_id g) (co_ne g) g.2.2.2.1 d z oz ▸ oz,xy,ey⟩

theorem co_row (g : co_process Q e o M₀) (ok : Q o k) (xk : Q x k) :
    SameRow Q x o := by
  obtain ⟨t,r,row⟩ := co_all g x
  obtain rfl := r.resolve_right (fun n => n ⟨k,xk,(row k).mpr ok⟩)
  exact row


/-- The last transition reaching the reference supplies a live
    label whose direction the reference misses. No previously
    witnessed transverse contact of the shift is used. -/
theorem co_rich (g : co_process Q e o M₀) :
    ¬ (∀ x y, Q e x → Q e y → SameRow Q x y) := by
  intro pin
  have sy := g.1
  obtain ⟨S,u,r,se,entry,_⟩ := co_ref (co_id g) (co_ne g)
  obtain ⟨f,_,q,_⟩ := er_last r (ex_live_e sy g.2.1) se
  apply q u _ entry
  right
  rintro ⟨k,fk,uk⟩
  obtain ⟨t,D,d,oo,kt,a,ra,r⟩ := co_rotate g k
  have br := d
  rcases co_axis (co_id g) a ra with eq|⟨⟨_,_,p,ea⟩,_⟩
  · subst a
    have ko : SameRow Q k o :=
      (ir_push_row br kt oo).mpr (fun z => (r z).symm)
    have eo := co_row g ((ko u).mp (sy _ _ uk)) entry
    exact q f (.inl rfl) ((eo f).mpr ((ko f).mp (sy _ _ fk)))
  obtain ⟨x,ex⟩ := br.left f
  obtain ⟨y,uy⟩ := br.left u
  have xy := lm_anchor_neighbors sy p ea pin x y
    ((r x).mpr ((br.edge kt ex).mp (sy _ _ fk))) ((r y).mpr ((br.edge kt uy).mp (sy _ _ uk)))
  have row := (ir_push_row br ex uy).mpr xy
  exact q f (.inl rfl) (sy _ _ ((row e).mpr (sy _ _ entry)))

theorem co_off (g : co_process Q e o M₀) (p : sc_pair Q M N) (ea : M e a) : ¬ Q o a := by
  intro hit
  apply co_rich g
  apply lm_anchor_neighbors g.1 (rb_shift_back p) ea
  intro x y ax ay t
  exact (co_row g hit (g.1 _ _ ax) t).trans (co_row g hit (g.1 _ _ ay) t).symm

/-- If the mark had a loop, its own projection on the reference
    direction would identify its entire row. The shift transfers this
    property to the reference, collapsing its neighboring rows. -/
theorem co_loop (g : co_process Q e o M₀) : ¬ Q o o := by
  intro loop
  have sy := g.1
  have m := g.2.1
  have off := co_off g (sc_refl Q) (rfl : e=e)
  obtain ⟨t,rt,et⟩ := (m.2.2 o e m.2.1).resolve_left off
  obtain ⟨⟨P,S,p,e_t⟩,_⟩ := (co_axis (co_id g) t rt).resolve_left (fun eq => off (eq ▸ sy _ _ et))
  have pin {x} (tx : Q t x) : SameRow Q x e := by
    have same := rb_shift_meet sy (sy _ _ tx) et
    have xe : Same Q e x e := by
      intro w rw
      have we : Aligned Q w e := total_aligned_flip ⟨_,rw,fun _ => Iff.rfl⟩
      exact fj_probe sy same (total_aligned_flip ((p.1.2.2 e_t w).mp we))
    obtain ⟨b,bx⟩ := m.1.onto x
    have bo := (m.1.compare (fun z => z t et) bx m.2.1).mpr xe
    have hit := (fj_probe sy bo (co_all g e)).mpr loop
    exact dc_parallel_row sy m.1 bx m.2.1 (co_row g loop hit)
  apply co_rich g
  apply lm_anchor_neighbors sy (rb_shift_back p) e_t
  exact fun _ _ tx ty z => (pin tx z).trans (pin ty z).symm

theorem co_origin (g : co_process Q e o M₀) : Origin Q o := by
  intro x ox
  obtain ⟨y,_,d,oo,xy,a,ra,r⟩ := co_rotate g x
  have oa := g.1 _ _ ((r o).mpr (d.edge xy oo |>.mp (g.1 _ _ ox)))
  rcases co_axis (co_id g) a ra with eq|⟨⟨_,_,p,m⟩,_⟩
  · exact co_loop g (eq ▸ oa)
  exact co_off g p m oa

#print axioms co_id
#print axioms co_ne
#print axioms co_all
#print axioms co_rotate
#print axioms co_row
#print axioms co_rich
#print axioms co_off
#print axioms co_loop
#print axioms co_origin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
