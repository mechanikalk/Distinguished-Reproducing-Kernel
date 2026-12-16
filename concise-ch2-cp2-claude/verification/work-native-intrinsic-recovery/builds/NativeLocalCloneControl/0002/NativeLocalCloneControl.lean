import NativeLocalCloneTests

/-! Even all four local tests together with a fork and a fully
realized scalar axis cannot exclude two representatives of the
diagonal corner. In particular they do not imply the existence
of an incidence chart. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
noncomputable section
namespace Concise.NativeIncidenceDiagram.Clone
open NativeIncidencePlane (Origin Radial Same Corner Grid Plus Times Opposite Conjugate AddPoint ChartMap)
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag)
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)
local notation "π" => collapse C
local notation "R" => relation C
local notation "E" => some C.E
local notation "F" => some C.F
local notation "I" => some (C.axisPoint imag)
variable {a b c d x y z : Option X}

open NativeSelection (vec_ext)
open NativeRelationSelection (orthogonal)

theorem reached (h : PointReached Q C.E C.F (C.axisPoint imag) (π x)) :
    PointReached R E F I x := by
  obtain ⟨u,hu⟩ := h
  exact ⟨fun n => some (u n),(arrival C).mpr hu⟩

theorem point_tests : PointTests R E F I := by
  have g := (chart_ground C).point
  have t := g.limits
  constructor
  · intro u h
    have h' := (rapid C).mp (((codes C).rapid _ _).mp h)
    obtain ⟨y,hy⟩ := t.finish ((g.codes.rapid _ _).mpr h')
    exact ⟨some y,((arrival C (x:=some y)).mpr ⟨(g.codes.rapid _ _).mpr h',hy⟩).2⟩
  · intro u v w x y z hu hv hw eq
    exact (plus C).mpr (t.plus ((arrival C).mp hu) ((arrival C).mp hv)
      ((arrival C).mp hw) (fun n => (plus C).mp (eq n)))
  · intro u v w x y z hu hv hw eq
    exact (times C).mpr (t.times ((arrival C).mp hu) ((arrival C).mp hv)
      ((arrival C).mp hw) (fun n => (times C).mp (eq n)))
  · intro u v x y hu hv eq
    exact (conjugate C).mpr (t.conjugate ((arrival C).mp hu) ((arrival C).mp hv)
      (fun n => (conjugate C).mp (eq n)))
  · intro x y hx hy he
    exact (t.hit _ _ ((axis C).mp hx) ((axis C).mp hy) he).imp (reached C) (reached C)

theorem sparse : SparseTests R E F I := by
  have t := point_tests C
  have k := codes C
  refine ⟨?_,t.plus,t.times,t.hit⟩
  intro a ha
  obtain ⟨z,hz⟩ := t.finish ha
  refine ⟨id,z,fun n => (k.le _ _).mpr (Nat.le_refl n),fun c hc => ?_⟩
  obtain ⟨m,hm⟩ := hz c hc
  exact ⟨m,fun n hn => ⟨hm n hn,hm _ ((k.le _ _).mpr (Nat.le_succ_of_le ((k.le _ _).mp hn)))⟩⟩

theorem no_chart : ¬ Nonempty (ChartMap R) :=
  fun ⟨D⟩ => not_separated C (chart_separation D)

theorem counterexample :
    ∃ (Y : Type) (P : Y → Y → Prop) (e f i : Y) (s : Scalar → Y),
      PencilMoves P e f ∧ Projection P e f ∧ Reflection P e f i ∧ SparseTests P e f i ∧
      PointTests P e f i ∧ AxisData P e f s ∧ s imag=i ∧ Fork P ∧ Box P ∧
      ¬ RowSeparation P ∧ ¬ Nonempty (ChartMap P) := by
  let D : ChartMap (@orthogonal 2) := {
    atPoint := id
    onto v := ⟨v 0,v 1,vec_ext _ _ rfl rfl⟩
    inj h := h
    incidence _ _ := Iff.rfl }
  exact ⟨_,relation D,_,_,_,_,moves D,projection D,reflection D,sparse D,point_tests D,
    data D,rfl,box_fork (box D),box D,not_separated D,no_chart D⟩

#print axioms point_tests
#print axioms sparse
#print axioms no_chart
#print axioms counterexample
end Concise.NativeIncidenceDiagram.Clone
