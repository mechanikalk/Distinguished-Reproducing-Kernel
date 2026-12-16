import ReturnMeetMove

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


/-- Transport a two-row bound along a whole incidence motion. -/
theorem mt_mv_few (d : Bridge Q Q D) (xy : D x y) (few : ex_few Q (Q y)) :
    ex_few Q (Q x) := by
  intro a b c xa xb xc
  obtain ⟨u,au⟩ := d.left a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨w,cw⟩ := d.left c
  rcases few u v w ((d.edge xy au).mp xa) ((d.edge xy bv).mp xb)
    ((d.edge xy cw).mp xc) with r|r|r
  · exact .inl ((ir_push_row d au bv).mpr r)
  · exact .inr (.inl ((ir_push_row d au cw).mpr r))
  exact .inr (.inr ((ir_push_row d bv cw).mpr r))

/-- Under stationarity each direction has a single row, so turns
may land at the literal reference. -/
theorem mt_mv_spin (sym : ∀ x y, Q x y → Q y x)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q e) (x : X) : ∃ D, Bridge Q Q D ∧ D x e := by
  obtain ⟨a,D,d,xa,ea⟩ := turn x
  obtain ⟨_,_,p,u⟩ := ex_cover_axis axes ea
  obtain ⟨T,g,v⟩ := ex_bridge sym d
  exact ⟨T,g,v x a e xa (fun t => (fixed _ _ p _ u t).symm)⟩

/-- The column k can meet only e and a single other row. -/
theorem mt_mv_small (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y) (fixed : rb_still Q e) :
    (∀ x, Q k x → x=e ∨ Q x e) ∧ ex_few Q (Q k) := by
  have either (x : X) (kx : Q k x) : x=e ∨ Q x e := by
    rcases mt_decide sym step self x with ⟨a,ra,xa⟩|q
    · obtain ⟨_,_,p,u⟩ := axes _ ra
      exact .inr (sym _ _ ((fixed _ _ p _ u x).mpr (sym _ _ xa)))
    exact .inl (pin _ q (sym _ _ kx))
  refine ⟨either,?_⟩
  intro u v w ku kv kw
  have joint {a b : X} (ka : Q k a) (kb : Q k b) (ae : Q a e) (be : Q b e) : SameRow Q a b :=
    mt_mv_cross sym step turn axes self pin ky still
      ⟨_,.inl rfl,fun _ => Iff.rfl⟩ ⟨_,.inl rfl,fun _ => Iff.rfl⟩ ae be (sym _ _ ka) (sym _ _ kb)
  rcases either u ku with rfl|ue
  · rcases either v kv with rfl|ve
    · exact .inl (fun _ => Iff.rfl)
    rcases either w kw with rfl|we
    · exact .inr (.inl (fun _ => Iff.rfl))
    exact .inr (.inr (joint kv kw ve we))
  rcases either v kv with rfl|ve
  · rcases either w kw with rfl|we
    · exact .inr (.inr (fun _ => Iff.rfl))
    exact .inr (.inl (joint ku kw ue we))
  exact .inl (joint ku kv ue ve)

/-- If k went to a point quiet at k, the bound of two neighbors per
row would hold everywhere. A common neighbor of k and its image would
then have three distinct neighbors. Without a common neighbor the two
points lie on one line and must have the same row, which is also
impossible. -/
theorem mt_preserved_false (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (turn : ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (self : sx_quiet Q e e) (ek : Q e k)
    (pin : ∀ z, sx_quiet Q e z → Q z k → z=e)
    (ky : M k y) (still : sx_quiet Q k y) : False := by
  have fixed := mt_preserved sym step turn axes self ek pin ky still
  have miss : ¬ Q y e :=
    ((ex_contact_of sym step self).2 _ _ ky).mp (sym _ _ ek) e (.inl rfl)
  obtain ⟨either,few⟩ := mt_mv_small sym step turn axes self pin ky still fixed
  obtain ⟨_,d,ke⟩ := mt_mv_spin sym turn axes fixed k
  have fe := mt_mv_few d.flip ke few
  have r : Radial Q k y := by
    right
    rintro ⟨t,kt,yt⟩
    have te := (either t kt).resolve_left (fun h => miss (h ▸ yt))
    obtain ⟨_,g,dt⟩ := mt_mv_spin sym turn axes fixed t
    rcases mt_mv_few g dt fe e k y te (sym _ _ kt) (sym _ _ yt) with eq|eq|eq
    · exact self e (.inl rfl) ((eq e).mpr (sym _ _ ek))
    · exact still k (.inl rfl) ((eq k).mp ek)
    exact miss ((eq e).mp (sym _ _ ek))
  obtain ⟨_,_,p,u⟩ := ex_orbit sym axes turn
    (show Aligned Q k y from ⟨_,r,fun _ => Iff.rfl⟩)
  exact miss ((rb_still_next sym fixed ek _ _ p _ u e).mp (sym _ _ ek))

#print axioms mt_mv_few
#print axioms mt_mv_spin
#print axioms mt_mv_small
#print axioms mt_preserved_false
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
