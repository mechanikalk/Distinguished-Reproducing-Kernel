import ReturnContactDatum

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

/-- The displacement carries coincident readings forward only. -/
def pmx_map (Q M : X → X → Prop) :=
  (∀ x, ∃ y, M x y) ∧ (∀ y, ∃ x, M x y) ∧
    ∀ {k x y u v}, ¬ Origin Q k → M x u → M y v →
      Same Q k x y → Same Q k u v

def pmx_step (Q : X → X → Prop) (e o : X) (M : X → X → Prop) :=
  pmx_map Q M ∧ M o e ∧
    ∀ x y, M x y → Q x e ∨ ∃ t, Radial Q e t ∧ Q y t

theorem pmx_of (m : Generation.Parallel Q M) : pmx_map Q M :=
  ⟨m.total,m.onto,fun nk u v => (m.compare nk u v).mp⟩

theorem pmx_join (p : pmx_map Q H) (m : pmx_map Q M) : pmx_map Q (Chain H M) := by
  refine ⟨?_,?_,fun nk ⟨_,a,b⟩ ⟨_,c,d⟩ h => m.2.2 nk b d (p.2.2 nk a c h)⟩
  · intro x
    obtain ⟨y,xy⟩ := p.1 x
    obtain ⟨z,yz⟩ := m.1 y
    exact ⟨z,y,xy,yz⟩
  intro z
  obtain ⟨y,yz⟩ := m.2.1 z
  obtain ⟨x,xy⟩ := p.2.1 y
  exact ⟨x,y,xy,yz⟩

theorem pmx_row (sym : ∀ x y, Q x y → Q y x) (m : pmx_map Q T)
    (ab : T x y) (cd : T z w) (h : SameRow Q x z) : SameRow Q y w := by
  intro k
  have test (nk : ¬ Origin Q k) : Q y k ↔ Q w k :=
    m.2.2 nk ab cd (fun t _ => h t) k (.inl rfl)
  exact ⟨fun g => (test (fun b => b y (sym _ _ g))).mp g,
    fun g => (test (fun b => b w (sym _ _ g))).mpr g⟩

theorem pmx_live (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M) : ¬ Origin Q e := by
  intro zero
  rcases step.2.2 _ _ step.2.1 with h|⟨t,_,h⟩
  · exact zero o (sym _ _ h)
  exact zero t h


theorem pmx_contact (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (quiet : sx_quiet Q e f) :
    (∃ b, Q b e) ∧ ∀ x y, M x y → (Q x e ↔ sx_quiet Q e y) := by
  obtain ⟨m,_,alt⟩ := step
  obtain ⟨b,bf⟩ := m.2.1 f
  have be := (alt _ _ bf).resolve_right fun ⟨_,rt,ft⟩ => quiet _ rt ft
  have ne : ¬ Origin Q e := fun z => z _ (sym _ _ be)
  refine ⟨⟨b,be⟩,?_⟩
  intro x y xy
  exact ⟨fun xe t rt yt => quiet t rt
    (((m.2.2 ne xy bf) (rb_shift_meet sym xe be) t rt).mp yt),
    fun off => (alt _ _ xy).resolve_right fun ⟨_,rt,yt⟩ => off _ rt yt⟩


theorem pmx_decide (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (quiet : sx_quiet Q e f) (y : X) :
    (∃ t, Radial Q e t ∧ Q y t) ∨ sx_quiet Q e y := by
  obtain ⟨x,xy⟩ := step.1.2.1 y
  exact (step.2.2 _ _ xy).elim (fun xe => .inr (((pmx_contact sym step quiet).2 _ _ xy).mp xe)) Or.inl


theorem pmx_intersect (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (quiet : sx_quiet Q e f) (nk : ¬ Origin Q k)
    (ind : ∀ t, Radial Q k t → ¬ Radial Q e t)
    (line : ∀ t, Radial Q k t → ∀ w, Radial Q k w → Aligned Q t w)
    (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  obtain ⟨a,az⟩ := step.1.2.1 z
  have no (x : X) (xe : Q x e) (same : Same Q k x a) : False := by
    obtain ⟨y,xy⟩ := step.1.1 x
    apply dis y (((pmx_contact sym step quiet).2 _ _ xy).mp xe)
    exact fun t rt h => kz t rt (((step.1.2.2 nk xy az) same t rt).mp h)
  have off : sx_quiet Q k a := by
    intro t rt at'
    apply ind t rt
    right
    rintro ⟨x,ex,tx⟩
    apply no x (sym _ _ ex)
    intro w rw
    obtain ⟨u,ru,row⟩ := line t rt w rw
    have useRow (p : X) : Q p u ↔ Q p w :=
      ⟨fun v => sym _ _ ((row p).mp (sym _ _ v)),fun v => sym _ _ ((row p).mpr (sym _ _ v))⟩
    exact (useRow x).symm.trans ((rb_shift_meet sym (sym _ _ tx) at' _ ru).trans (useRow a))
  exact no z ze fun t rt =>
    ⟨fun h => (kz t rt h).elim,fun h => (off t rt h).elim⟩


theorem pmx_common (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (turn : ∀ x, ¬¬ ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y)
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a)
    (quiet : sx_quiet Q e f)
    (off : ¬ Aligned Q e k) (ze : Q z e) (kz : sx_quiet Q k z)
    (dis : ∀ y, sx_quiet Q e y → sx_quiet Q k y → False) : False := by
  apply turn k
  intro h
  have nk : ¬ Origin Q k := by
    obtain ⟨_,_,d,ka,ea⟩ := h
    obtain ⟨_,_,m,u⟩ := ex_cover_axis axes ea
    exact fun t => pmx_live sym step ((sc_origin m u).mpr ((d.origin ka).mp t))
  refine pmx_intersect sym step quiet nk ?_ ?_ ze kz dis
  · intro t kt et
    obtain ⟨_,_,p,v⟩ := axes _ et
    exact off (total_aligned_flip ((p.1.2.2 v k).mpr ⟨t,kt,fun _ => Iff.rfl⟩))
  intro t kt w kw
  obtain ⟨_,_,p,v⟩ := lc_orbit axes h (show Aligned Q k t from ⟨t,kt,fun _ => Iff.rfl⟩)
  exact total_aligned_flip ((p.1.2.2 v w).mp
    (total_aligned_flip ⟨w,kw,fun _ => Iff.rfl⟩))


theorem pmx_detect (sym : ∀ x y, Q x y → Q y x) (step : pmx_step Q e o M)
    (src : ∀ x, Q x e → ∃ a D, Bridge Q Q D ∧ D x a ∧ ∃ H J, sc_pair Q H J ∧ H e a)
    (axis : pj_axis Q e o) (zero : Origin Q o) (d : Bridge Q Q D) (xa : D x a)
    (m : sc_pair Q H J) (ea : H e a) (y : X) :
    (∃ b U, Bridge Q Q U ∧ U y b ∧ Aligned Q e b) ∨ sx_quiet Q x y := by
  obtain ⟨w,yw⟩ := d.left y
  rcases pmx_decide sym step (f:=o) (fun t _ => zero t) w with ⟨t,rt,wt⟩|silent
  · obtain ⟨⟨_,_,p,et⟩,_⟩ := (axis _ rt).resolve_left (fun eq => zero w (eq ▸ sym _ _ wt))
    obtain ⟨b,U,u,wb,eb⟩ := lc_touch sym src p et wt
    exact .inl ⟨_,_,rr_compose d u,⟨w,yw,wb⟩,eb⟩
  right
  apply rr_quiet d.flip xa yw
  intro t rt wt
  obtain ⟨v,rv,row⟩ := total_aligned_flip ((m.1.2.2 ea t).mpr
    (total_aligned_flip ⟨_,rt,fun _ => Iff.rfl⟩))
  exact silent _ rv (sym _ _ ((row w).mpr (sym _ _ wt)))



#print axioms pmx_map
#print axioms pmx_step
#print axioms pmx_of
#print axioms pmx_join
#print axioms pmx_row
#print axioms pmx_live
#print axioms pmx_contact
#print axioms pmx_decide
#print axioms pmx_intersect
#print axioms pmx_common
#print axioms pmx_detect
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
