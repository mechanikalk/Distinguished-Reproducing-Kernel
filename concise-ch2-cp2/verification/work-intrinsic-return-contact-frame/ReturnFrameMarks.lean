import ReturnFrameAlign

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


/-- Opposite legs transport the displacement to any paired image with
a uniquely named row. This does not require an origin or a chart. -/
theorem cf_retarget (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (p : sc_pair Q H J) (et : H e t) (pin : ∀ z, SameRow Q t z → z=t) :
    ∃ b N, ex_shift Q t b N := by
  have par {A B : X → X → Prop} (m : sc_pair Q A B) : Generation.Parallel Q A :=
    ⟨m.1.1,m.1.2.1,fun _ x y => ⟨tn_same sym m x y,tn_same sym (tn_back m) x y⟩⟩
  have q := sc_swap sym p
  obtain ⟨b,ob⟩ := q.1.1 o
  refine ⟨b,_,chain_parallel (parallel_reverse (par q)) (chain_parallel step.1 (par p)),
    ⟨o,ob,e,step.2.1,et⟩,?_⟩
  rintro x y ⟨a,ax,c,ac,cy⟩
  rcases step.2.2 _ _ ac with ae|⟨i,ri,ci⟩
  · exact .inl ((q.2.2 ax et).mp ae)
  obtain ⟨j,ij⟩ := q.1.1 i
  have ej := (q.1.2.2 ij e).mp ⟨_,ri,fun _ => Iff.rfl⟩
  obtain ⟨u,ru,row⟩ := total_aligned_flip ((p.1.2.2 et j).mp (total_aligned_flip ej))
  refine .inr ⟨j,?_,(p.2.2 cy ij).mp ci⟩
  rcases ru with rfl|no
  · exact .inl (pin _ row).symm
  exact .inr fun ⟨z,tz,jz⟩ => no ⟨z,tz,(row z).mpr jz⟩

/-- If the marks coincide the axis is fully covered. The two local
turns then provide all alignments, even if the reference has duplicates. -/
theorem cf_covered (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (axes : ∀ a, Radial Q e a → ∃ P R, sc_pair Q P R ∧ P e a) :
    ∀ x, ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q e y := by
  intro y
  obtain ⟨x,xy⟩ := step.1.onto y
  rcases step.2.2 _ _ xy with xe|⟨t,rt,yt⟩
  · exact (loc _ _ xy xe).2
  obtain ⟨_,_,p,et⟩ := axes _ rt
  obtain ⟨w,wy⟩ := p.2.1.2.1 y
  have we := sym _ _ ((p.2.2 et wy).mpr (sym _ _ yt))
  obtain ⟨u,wu⟩ := step.1.total w
  obtain ⟨a,D,d,wa,ea,_⟩ := (loc w u wu we).1
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,ea'⟩ := ex_cover_axis axes ea
  have ab := (ir_aligned d wa yb).mp (p.2.1.aligned wy)
  exact ⟨b,D,d,yb,total_aligned_flip ((m.1.2.2 ea' b).mpr (total_aligned_flip ab))⟩

/-- If both marks were e, the displacement would fix e. It would
supply a different positive target t on the same axis. The isolated
return at t then gives the positive-column obstruction in its own frame. -/
theorem cf_marks (sym : ∀ x y, Q x y → Q y x) (step : ex_shift Q e o M)
    (loc : ∀ x y, M x y → Q x e →
      (∃ a D, Bridge Q Q D ∧ D x a ∧ Aligned Q e a ∧ a≠o) ∧
      (∃ b T, Bridge Q Q T ∧ T y b ∧ Aligned Q e b))
    (trial : ∃ f D, sx_quiet Q e f ∧ Bridge Q Q D ∧ D f e ∧ co_trials Q e o D) : e≠o := by
  intro eq
  subst o
  obtain ⟨f,D,q,_,_,test⟩ := trial
  have no : ¬ Q e e := fun ee =>
    ((ex_contact_of sym step q).2 _ _ step.2.1).mp ee e (.inl rfl) ee
  obtain ⟨t,rt,et⟩ := (step.2.2 _ _ step.2.1).resolve_left no
  have ne : t≠e := fun eq => no (eq ▸ et)
  have axes (a) (ra : Radial Q e a) : ∃ P R, sc_pair Q P R ∧ P e a :=
    (co_axis test _ ra).elim (fun eq => ⟨_,_,sc_refl Q,eq.symm⟩) And.left
  have turn := cf_covered sym step loc axes
  obtain ⟨⟨_,_,p,move⟩,unique⟩ := (co_axis test t rt).resolve_left ne
  obtain ⟨_,_,S,k,m,w,st,_,pin,_⟩ := (test t rt).resolve_left ne
  obtain ⟨_,r,_⟩ := co_trace m w
  have l := sc_layer r
  have te := total_aligned_flip (show Aligned Q e t from ⟨_,rt,fun _ => Iff.rfl⟩)
  have along {a} := ex_along (k:=a) sym axes turn te
  have se : S e := l (fun A => A t → A e) along
    (fun _ _ ⟨a,na,ha,at'⟩ => ⟨a,na,ha,along at'⟩) st
  obtain ⟨a,b⟩ := mt_pos_layer sym step turn axes ⟨_,rt,et⟩ l se
  have back {y} (h : sx_quiet Q t y) : sx_quiet Q e y :=
    ex_reverse sym axes turn (along (ex_reverse sym axes turn h))
  have one := fun y (h : sx_quiet Q t y) => a y (back h)
  have two := fun y z (h : sx_quiet Q t y) => b y z (back h)
  have axes' (x) (rx : Radial Q t x) : ∃ P R, sc_pair Q P R ∧ P t x :=
    ex_orbit sym axes turn ⟨_,rx,fun _ => Iff.rfl⟩
  have turn' (x) : ∃ y D, Bridge Q Q D ∧ D x y ∧ Aligned Q t y := by
    obtain ⟨y,U,d,xy,ey⟩ := turn x
    exact ⟨y,U,d,xy,ex_transitive sym axes turn te ey⟩
  have qt := ex_reverse sym axes turn
    (ex_along sym axes turn (total_aligned_flip te) (ex_reverse sym axes turn q))
  obtain ⟨_,_,moved⟩ := cf_retarget sym step p move unique
  have re : Radial Q t e := .inr (fun ⟨z,tz,ez⟩ =>
    (rt.resolve_left (fun h => ne h.symm)) ⟨z,ez,tz⟩)
  apply mt_pos_column sym turn' axes' ⟨_,re,sym _ _ et⟩ qt pin one two
  intro tk
  have apart : ¬ Aligned Q t f :=
    fun tf => ex_along sym axes' turn' (total_aligned_flip tf) qt e re (sym _ _ et)
  apply apart
  refine ⟨f,.inr ?_,fun _ => Iff.rfl⟩
  rintro ⟨z,tz,fz⟩
  apply mt_pos_touch sym moved turn' axes' qt pin two tk (sym _ _ tz)
  intro al
  exact ex_along sym axes' turn' al (ex_reverse sym axes' turn' qt) f (.inl rfl) (sym _ _ fz)

#print axioms cf_retarget
#print axioms cf_covered
#print axioms cf_marks
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
