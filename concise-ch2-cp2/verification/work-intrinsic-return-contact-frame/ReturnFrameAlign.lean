import ReturnUnitRecord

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


/-- Transfer a turn at a contact with e along a paired motion. The
turn on the original label serves again at the displaced label. -/
theorem cf_transfer (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (axis : pj_axis Q e o) (p : sc_pair Q P T) (et : P e t) (yt : Q y t) :
    ∃ b D, Bridge Q Q D ∧ D y b ∧ Aligned Q e b := by
  obtain ⟨x,xy⟩ := p.2.1.2.1 y
  have xe := sym _ _ ((p.2.2 et xy).mpr (sym _ _ yt))
  obtain ⟨u,xu⟩ := step.1.total x
  obtain ⟨a,D,d,xa,ea,ne⟩ := (loc x u xu xe).1
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨⟨_,_,m,ea'⟩,_⟩ := (axis a (co_radial axis (mt_ne step free) ea)).resolve_left ne
  have ab := (ir_aligned d xa yb).mp (p.2.1.aligned xy)
  exact ⟨b,D,d,yb,total_aligned_flip ((m.1.2.2 ea' b).mpr (total_aligned_flip ab))⟩

/-- With the local turns it is already impossible that the reference
reaches every radial label. Such coverage would propagate turns
everywhere, contradicting the isolated contact test. -/
theorem cf_no_cover (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) :
    ¬ ∀ t, Radial Q e t → ∃ P R, sc_pair Q P R ∧ P e t := by
  intro all
  refine mt_no_cover sym step free ⟨?_,trial⟩ all
  obtain ⟨_,_,_,_,_,test⟩ := trial
  intro y
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2 _ _ xy with xe|⟨t,rt,yt⟩
  · exact (loc _ _ xy xe).2
  obtain ⟨_,_,m,et⟩ := all t rt
  exact cf_transfer sym step free loc (co_axis test) m et yt

/-- The uncovered label is radial and fixed on rows by all pairs. -/
theorem cf_exception
    (no : ¬ ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (loc : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a) :
    e≠o ∧ (¬ ∃ z, Q e z ∧ Q o z) ∧ (¬ ∃ P R, sc_pair Q P R ∧ P e o) ∧
    rb_still Q o := by
  have lost : ¬ ∃ P R, sc_pair Q P R ∧ P e o :=
    fun p => no fun _ r => (loc _ r).elim (fun eq => eq.symm ▸ p) id
  have neq : e≠o := fun eq => lost ⟨_,_,sc_refl Q,eq⟩
  have miss : ¬ ∃ z, Q e z ∧ Q o z := by
    intro t
    apply no
    intro a ra
    exact (loc _ ra).resolve_left fun eq =>
      (ra.resolve_left (fun h => neq (h.trans eq))) (eq.symm ▸ t)
  refine ⟨neq,miss,lost,?_⟩
  intro P R p z oz
  obtain ⟨a,ra,row⟩ := (p.1.2.2 oz e).mp ⟨o,.inr miss,fun _ => Iff.rfl⟩
  rcases loc a ra with eq|⟨_,_,m,ea⟩
  · exact eq ▸ row
  obtain ⟨_,n,go⟩ := ge_saturate m
  exact (lost ⟨_,_,sc_join n (rb_shift_back p),z,go _ _ _ ea row,oz⟩).elim

/-- The moving case of the earlier exception argument needs only the
transverse motion. No global alignment has been established yet. -/
theorem cf_moving (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D)
    (axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a)
    (fixed : rb_still Q o) (move : ¬ rb_still Q e) : Origin Q o := by
  obtain ⟨f,_,q,d,fe,_⟩ := trial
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

/-- A local bridge at each neighbour suffices to exclude a contact
at the exception when e is stationary. Every path of length two
from e can be returned to e. Therefore every label without a loop
must be o, so every bridge fixes o. -/
theorem cf_stationary (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D)
    (miss : ¬ ∃ z, Q e z ∧ Q o z) (fixed : rb_still Q e) : Origin Q o := by
  obtain ⟨_,_,q,_,_,test⟩ := trial
  have ne := ex_live_e sym step
  have neq := mt_ne step free
  have axis (x : X) (r : Radial Q e x) : x=e ∨ x=o := by
    rcases co_axis test _ r with eq|⟨⟨_,_,p,ex⟩,_⟩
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
  have oo := (contact e o ey).mp ee o (.inr miss)
  have one (x : X) (xe : Q x e) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨u,xu⟩ := step.1.total x
    obtain ⟨a,D,d,xa,ea,away⟩ := (loc x u xu xe).1
    exact ⟨D,d,((axis a (co_radial (co_axis test) neq ea)).resolve_right away) ▸ xa⟩
  have two (x z : X) (ez : Q e z) (xz : Q x z) : ∃ D, Bridge Q Q D ∧ D x e := by
    obtain ⟨D,d,ze⟩ := one _ (sym _ _ ez)
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨T,m,ue⟩ := one u ((d.edge xu ze).mp xz)
    exact ⟨_,rr_compose d m,u,xu,ue⟩
  have only (x : X) (off : ¬ Q x x) : x=o := by
    refine (axis x (.inr ?_)).resolve_left (fun eq => off (eq.symm ▸ ee))
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    exact off ((d.edge xe xe).mpr ee)
  intro x ox
  have rx : Radial Q e x := by
    right
    rintro ⟨z,ez,xz⟩
    obtain ⟨_,d,xe⟩ := two x z ez xz
    obtain ⟨b,ob⟩ := d.left o
    have bo := only b (fun loop => oo ((d.edge ob ob).mpr loop))
    exact no (bo ▸ (d.edge ob xe).mp ox)
  exact (axis x rx).elim (fun eq => no (eq ▸ ox)) (fun eq => oo (eq ▸ ox))

/-- Derive the empty row before using global turns. -/
theorem cf_origin (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : Origin Q o := by
  have no := cf_no_cover sym step free loc trial
  have axis : ∀ a, Radial Q e a → a=o ∨ ∃ P R, sc_pair Q P R ∧ P e a := by
    obtain ⟨_,_,_,_,_,test⟩ := trial
    exact fun _ r => (co_axis test _ r).imp id And.left
  obtain ⟨_,miss,_,fixed⟩ := cf_exception no axis
  intro t ot
  have move : ¬ rb_still Q e := fun q => cf_stationary sym step free loc trial miss q t ot
  exact cf_moving sym step trial axis fixed move t ot

/-- The only two requests for alignment are at the ends of a step
starting on the reference contact row. -/
theorem cf_turns (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : co_turns Q e o := by
  have zero := cf_origin sym step free loc trial
  refine ⟨?_,trial⟩
  obtain ⟨_,_,_,_,_,test⟩ := trial
  intro y
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2 _ _ xy with xe|⟨t,rt,yt⟩
  · exact (loc _ _ xy xe).2
  rcases co_axis test t rt with eq|⟨⟨_,_,m,et⟩,_⟩
  · exact (zero _ (eq ▸ sym _ _ yt)).elim
  exact cf_transfer sym step free loc (co_axis test) m et yt

/-- A contact at the old label keeps its aligned image away from
the exception, since that row is empty. -/
theorem cf_align (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (free : ¬ M e e) (turns : co_turns Q e o) :
    ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b) := by
  have zero := mt_origin sym step free turns
  intro x y _ xe
  obtain ⟨a,D,d,xa,ea⟩ := turns.1 x
  exact ⟨⟨a,D,d,xa,ea,fun eq => (d.origin xa).mpr (eq.symm ▸ zero) e xe⟩,turns.1 y⟩

/-- The displacement cannot fix e. The reverse parallel relation
would give identical rows at the two distinct marks. -/
theorem cf_free (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M) (ne : e≠o)
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : ¬ M e e := by
  obtain ⟨_,_,_,_,_,test⟩ := trial
  intro ee
  have row : SameRow Q e o :=
    dc_parallel_row sym (parallel_reverse step.1) ee step.2.1 (fun _ => Iff.rfl)
  exact ne (((co_axis test e (.inl rfl)).resolve_left ne).2 o row).symm

#print axioms cf_transfer
#print axioms cf_no_cover
#print axioms cf_exception
#print axioms cf_moving
#print axioms cf_stationary
#print axioms cf_origin
#print axioms cf_turns
#print axioms cf_align
#print axioms cf_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
