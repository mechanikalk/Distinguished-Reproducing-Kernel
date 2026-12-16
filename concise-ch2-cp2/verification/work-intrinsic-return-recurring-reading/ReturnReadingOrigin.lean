import ReturnLocalWeak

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
/-- When visibility holds in two directions the paired motions must miss a radial label. -/
theorem rg_partial (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) :
    ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a := by
  intro axes
  have turn := lc_weak sym axes loc
  have live (x : X) : ¬ Origin Q x := by
    intro zero
    apply turn x
    rintro ⟨a,D,d,xa,ea⟩
    obtain ⟨_,_,p,v⟩ := ex_cover_axis axes ea
    exact ex_live_e sym step ((sc_origin p v).mpr ((d.origin xa).mp zero))
  have back := lc_reverse sym axes turn q
  obtain ⟨a,r,ea⟩ := (mt_decide sym step q e).resolve_right
    (fun silent => live e (seen e silent back))
  have off : ¬ Aligned Q e f := fun al =>
    lc_along sym axes turn (total_aligned_flip al) q a r ea
  have fa := lc_along sym axes turn (show Aligned Q e a from ⟨a,r,fun _ => Iff.rfl⟩) back
  exact lc_common sym step turn axes q off (sym _ _ ea) fa
    (fun y ey fy => live y (seen y ey fy))

/-- If every pair fixes the reference there are only two points
on its axis. The shift then forces the two quiet classes to intersect. -/
theorem rg_immobile (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  have ne := ex_live_e sym step
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases ax _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
    · exact .inr eq
    have same := fixed _ _ p _ ex
    exact .inl (r.resolve_right fun h => ne fun t et => h ⟨t,et,(same _).mp et⟩).symm
  have contact := (ex_contact_of sym step q).2
  have no : ¬ Q o e := fun oe => (contact o e step.2.1).mp oe o (.inr miss) (sym _ _ oe)
  obtain ⟨t,r,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have te := (axis _ r).resolve_right fun h => no (h ▸ sym _ _ et)
  have ee : Q e e := te ▸ et
  obtain ⟨y,ey⟩ := step.1.total e
  have ry : Radial Q e y := by
    right
    rintro ⟨k,ek,yk⟩
    have same := (step.1.compare (fun h => h e (sym _ _ ek)) step.2.1 ey).mpr (rb_shift_meet sym ek yk)
    exact miss ⟨k,ek,(same k (.inl rfl)).mpr ek⟩
  have yo := (axis _ ry).resolve_left fun eq => free (eq ▸ ey)
  subst y
  have quiet := (contact e o ey).mp ee
  have nf : ¬ Origin Q f := fun z => ne ((d.origin fe).mp z)
  have ar : Radial Q e o := .inr miss
  have endpoints (t : X) (rt : Radial Q f t) : D t e ∨ D t o := by
    obtain ⟨j,tj,_,rj⟩ := d.ray fe rt
    exact (axis j rj).elim (fun h => .inl (h ▸ tj)) (fun h => .inr (h ▸ tj))
  have line (t : X) (rt : Radial Q f t) (w : X) (rw : Radial Q f w) :
      Aligned Q t w := by
    have al : Aligned Q e o := ⟨o,ar,fun _ => Iff.rfl⟩
    rcases endpoints t rt with p|p <;> rcases endpoints w rw with h|h
    · exact (ir_aligned d p h).mpr ⟨e,.inl rfl,fun _ => Iff.rfl⟩
    · exact (ir_aligned d p h).mpr al
    · exact (ir_aligned d p h).mpr (total_aligned_flip al)
    exact (ir_aligned d p h).mpr ⟨o,.inl rfl,fun _ => Iff.rfl⟩
  intro k ok
  have dis (z : X) (ez : sx_quiet Q e z) (fz : sx_quiet Q f z) : False := by
    have empty := seen z ez fz
    exact (axis _ (zero_axis empty)).elim
      (fun h => ne (h ▸ empty)) (fun h => empty k (h.symm ▸ ok))
  have off {a b} (ra : Radial Q f a) (rb : Radial Q e b) (ba : Q b a) : D a o := by
    apply (endpoints _ ra).resolve_left
    intro ae
    have row : SameRow Q f a := (ir_push_row d fe ae).mpr (fun _ => Iff.rfl)
    exact q b rb ((row b).mpr (sym _ _ ba))
  have back : sx_quiet Q f e := by
    intro a ra ea
    have ao := off ra (.inl rfl) ea
    apply dis o quiet
    intro b rb ob
    have row := (ir_push_row d ao (off rb ar ob)).mpr (fun _ => Iff.rfl)
    exact miss ⟨a,ea,sym _ _ ((row o).mpr (sym _ _ ob))⟩
  have ind (a : X) (ra : Radial Q f a) (re : Radial Q e a) : False := by
    rcases axis a re with h|h
    · exact back e (h ▸ ra) ee
    subst a
    apply dis o quiet
    intro b rb ob
    rcases endpoints o ra with oe|oo
    · have row := (ir_push_row d fe oe).mpr (fun _ => Iff.rfl)
      exact q o ar ((row o).mpr ((d.edge oe oe).mpr ee))
    exact quiet o ar ((d.edge oo (off rb ar ob)).mp ob)
  exact mt_intersect sym step q nf ind line ee back dis

/-- For a mobile reference the partner and its trial are unnecessary. -/
theorem rg_mobile (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  have nf : ¬ Origin Q f := fun h => ex_live_e sym step ((d.origin fe).mp h)
  obtain ⟨m,oe,alt⟩ := step
  obtain ⟨b,bf⟩ := m.onto f
  have be := (alt _ _ bf).resolve_right fun ⟨a,ra,fa⟩ => q _ ra fa
  have alone (x : X) (ox : Q o x) : x=o := by
    have stop := rb_still_next sym fixed ox
    have rx : Radial Q e x := by
      right
      rintro ⟨k,ek,xk⟩
      exact move (rb_still_next sym (rb_still_next sym stop xk) (sym _ _ ek))
    rcases axis x rx with eq|⟨_,_,p,ex⟩
    · exact eq
    have row := stop _ _ (rb_shift_back p) e ex
    obtain rfl := rx.resolve_right fun miss =>
      miss ⟨b,sym _ _ be,(row b).mpr (sym _ _ be)⟩
    exact (move stop).elim
  intro t ot
  have oo : Q o o := alone t ot ▸ ot
  apply nf
  intro u fu
  have uf := sym _ _ fu
  apply q u _ fu
  right
  rintro ⟨k,ek,uk⟩
  have ko : Radial Q k o := by
    right
    rintro ⟨z,kz,oz⟩
    obtain rfl := alone z oz
    exact move (rb_still_next sym (rb_still_next sym fixed (sym _ _ kz)) (sym _ _ ek))
  obtain ⟨x,xu⟩ := m.onto u
  have same := (m.compare (fun z => z e (sym _ _ ek)) oe xu).mpr (rb_shift_meet sym ek uk)
  obtain rfl := alone x (sym _ _ ((same o ko).mp oo))
  exact q e (.inl rfl) (sym _ _ ((dc_parallel_row sym m oe xu (fun _ => Iff.rfl) f).mpr uf))

/-- The omitted label has an empty row. No orbit comparison or
simultaneous product assumption is used. -/
theorem rg_empty (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a)
    (q : sx_quiet Q e f) (d : Bridge Q Q D) (fe : D f e)
    (ax : pj_axis Q e o)
    (seen : ∀ x, sx_quiet Q e x → sx_quiet Q f x → Origin Q x) : Origin Q o := by
  have no := rg_partial sym step loc q seen
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a :=
    fun _ r => (ax _ r).imp id And.left
  obtain ⟨ne,miss,_,fixed⟩ := cf_exception no axis
  have free : ¬ M e e := by
    intro ee
    have row := dc_parallel_row sym (parallel_reverse step.1) ee step.2.1 (fun _ => Iff.rfl)
    exact ne (((ax e (.inl rfl)).resolve_left ne).2 o row).symm
  intro z oz
  exact rg_mobile sym step q d fe axis fixed
    (fun v => rg_immobile sym step free q d fe ax seen miss v z oz) z oz

#print axioms rg_partial
#print axioms rg_immobile
#print axioms rg_mobile
#print axioms rg_empty
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
