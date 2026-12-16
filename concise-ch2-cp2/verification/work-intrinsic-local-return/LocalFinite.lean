import LocalExpansion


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

/-- A predecessor of the origin is distinct from the origin and
    cannot return the origin on its own diagonal. -/
theorem lg_miss (r : ReturnsAt K e f o) (sl : Slide (Links K) f M)
    (me : M o e) (mo : M x o) : x≠o ∧ ¬ K x x o := by
  have edge : Links K e x := links_swap ((compact_link r).mp (lg_predecessor r sl me mo))
  refine ⟨fun eq => r.spine.origin e (eq ▸ links_swap edge),?_⟩
  intro h
  have rad := (r.spine.predecessor sl me mo).1
  rcases rad with eq|no
  · subst x
    exact r.active (r.spine.double_zero ⟨_,r.spine.origin,slide_read r.spine sl me (.inl rfl) mo⟩)
  exact no ⟨x,edge,(compact_link r).mp h⟩

/-- Finite enumeration need not decide equality of arbitrary points.
    It suffices to distinguish the origin from each possible output.
    Even this distinction is required only for members of the batch. -/
theorem lg_find (g : OrbitEquation K e f o)
    (axis : AxisCover K e o) (ho : Origin (Links K) o) (ne : ¬ Origin (Links K) e)
    {S : X → Prop} (small : Batch (Growth.Step K S)) (old : ¬ S o)
    (nn : ¬¬ Growth.Step K S o) : ∃ a b, S a ∧ S b ∧ K a b o := by
  obtain ⟨U,finite,h⟩ := small
  have test (y : X) (uy : U y) : y=o ∨ y≠o := by
    rcases (h y).mpr uy with sy|⟨_,_,_,_,cell⟩
    · exact .inr (fun eq => old (eq ▸ sy))
    rcases axis y ⟨_,lg_radial g cell,fun _ => Iff.rfl⟩ with eq|p
    · exact .inl eq
    exact .inr (fun eq => p.live ne (eq.symm ▸ ho))
  rcases Release.search finite (fun y => y=o) test with ⟨y,u,eq⟩|no
  · exact ((h o).mpr (eq ▸ u)).resolve_left old
  exact (nn (fun hit => no o ((h o).mp hit) rfl)).elim

/-- Only the successors of the single pair e,x are inspected.
    The diagonal of x cannot supply the origin. Every other case
    gives an incidence at the first mark. -/
theorem lg_edge (g : OrbitEquation K e f o) (axis : AxisCover K e o)
    (row : ConstantRow K o e) (weak : ¬¬ (ReturnsAt K e f o ∧ script_sign_history K))
    (sl : Slide (Links K) f M) (me : M o e) (mo : M x o)
    (small : Batch (Growth.Step K (fun y => y=e ∨ y=x))) : ∃ t, Links K e t := by
  have ho : Origin (Links K) o := fun z h => weak (fun d => d.1.spine.origin z h)
  have ne : ¬ Origin (Links K) e := fun h => weak (fun d => d.1.active h)
  have old : ¬ (o=e ∨ o=x) := by
    rintro (h|h)
    · exact ne (h ▸ ho)
    exact weak (fun d => (lg_miss d.1 sl me mo).1 h.symm)
  have nn : ¬¬ Growth.Step K (fun y => y=e ∨ y=x) o :=
    fun no => weak (fun d => no (.inr ⟨x,e,.inr rfl,.inl rfl,lg_predecessor d.1 sl me mo⟩))
  obtain ⟨a,b,sa,sb,cell⟩ := lg_find g axis ho ne small old nn
  rcases sa with rfl|rfl
  · exact ⟨b,.inl ⟨_,_,cell,row⟩⟩
  rcases sb with rfl|rfl
  · exact ⟨_,.inr ⟨_,_,cell,row⟩⟩
  exact (weak (fun d => (lg_miss d.1 sl me mo).2 cell)).elim

/-- The only finite-output test needed is on pairs containing e.
    One occupied cell in each row suffices. -/
theorem lg_pairs :
    ((∃ a b : X, a≠b) ∧ (∀ u, ∃ v w, K u v w) ∧
      (∀ x, Batch (Growth.Step K (fun y => y=e ∨ y=x))) ∧
      OrbitEquation K e f o ∧ lg_repeat K e o ∧ lg_near K e ∧ lr_first K e f) ↔
      ReturnsAt K e f o ∧ script_sign_history K := by
  constructor
  · rintro ⟨many,rows,small,g,rep,near,loc⟩
    obtain ⟨_,row,axis,_,weak,M,x,sl,me,mo,_⟩ := lg_partial g many rows rep near loc
    obtain ⟨t,et⟩ := lg_edge g axis.1 row weak sl me mo (small x)
    obtain ⟨_,_,cell⟩ := rows e
    exact lg_start g rep near loc (g.varies (g.productive.mp ⟨_,_,_,cell⟩) many) et
  rintro ⟨r,h⟩
  obtain ⟨many,col,tests⟩ := lg_column_iff.mpr ⟨r,h⟩
  exact ⟨many,fun u => ⟨e,col u⟩,fun x => Release.finite_next r
    (Release.insert x (Release.single e)),tests⟩

/-- The primary input uses ordinary expansion and three local tests.
    It makes no assumption that even one cell has been read. -/
def lg_input (K : X → X → X → Prop) (e f o : X) :=
  Expands K (SaturatedRead K e f (JointRead K e f o)) ∧
  lg_repeat K e o ∧ lg_near K e ∧ lr_first K e f

theorem lg_exact : lg_input K e f o ↔ ReturnsAt K e f o ∧ script_sign_history K := by
  constructor
  · rintro ⟨ex,rep,near,loc⟩
    obtain ⟨g,ad⟩ := Release.recover ex
    obtain ⟨_,_,ne⟩ := ad e
    refine lg_pairs.mp ⟨⟨_,_,ne⟩,?_,?_,g,rep,near,loc⟩
    · intro u
      obtain ⟨w,cell,_⟩ := ad u
      exact ⟨u,w,cell⟩
    intro x
    exact (ex _ (Release.insert x (Release.single e)) ⟨_,.inl rfl⟩).1
  rintro ⟨r,h⟩
  exact ⟨Release.expands (datum_full r.datum) r.2,(lg_column_iff.mpr ⟨r,h⟩).2.2.2⟩

theorem lg_finite : lg_input K e f o ↔ lg_column K e f o :=
  lg_exact.trans lg_column_iff.symm

theorem lg_frame : lg_input K e f o ↔ mf_input K e f o :=
  lg_exact.trans mf_exact.symm

theorem lg_unmarked :
    (∃ e f o, lg_input K e f o) ↔ WholeComparison K ∧ script_sign_history K :=
  (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => lg_frame).trans mf_unmarked

#print axioms lg_miss
#print axioms lg_find
#print axioms lg_edge
#print axioms lg_pairs
#print axioms lg_input
#print axioms lg_exact
#print axioms lg_finite
#print axioms lg_frame
#print axioms lg_unmarked
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
