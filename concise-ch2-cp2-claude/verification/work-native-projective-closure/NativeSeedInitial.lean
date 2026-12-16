import NativeSeedSupport

/-! An alternative test using the initial rows alone. The predicate
on raw tables mentions neither a completed reading nor a later checker.
Once the geometric and limit conditions have been recovered, the two
possible signs are distinguished by the unit diagonal. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

variable {K L : X → X → X → Prop}

/-- Test the earlier initial address table at the recovered label.
All input addresses in each row must agree with its conclusion. -/
def InitialRows (Q : X → X → Prop) (e f i : X) :=
  ∃ t, Axis.Initial Q e f t ∧ Axis.RowEquation Q e f i t

def InitialTable (K : X → X → X → Prop) :=
  Populated K ∧
  (∀ o u e a, ConstantRow K o e → ConstantRow K u a → e=a) ∧
  (∀ o e, ConstantRow K o e → ∃ f i, InitialRows (TableEdges K) e f i) ∧
  Agree K (Recompute K)

theorem InitialRows.constraints (r : InitialRows Q e f i) : Pressure Q e f i := by
  obtain ⟨_,table,rows⟩ := r
  exact rows.back.pressure table

theorem InitialRows.inputs (r : InitialRows Q e f i) : Three Q e f i :=
  pressure_iff.mp r.constraints

theorem initial_rows : InitialRows Q e f i ↔ Three Q e f i := by
  refine ⟨InitialRows.inputs,?_⟩
  intro h
  have g := pressure_iff.mpr h
  obtain ⟨t,table,_⟩ := Axis.initial_direct (Axis.from_pressure g)
  exact ⟨t,table,Axis.pressure_rows g table⟩

theorem InitialTable.completed (a : InitialTable K) : Completed K := by
  obtain ⟨pop,unit,rows,equal⟩ := a
  have results (o e : X) (k : ConstantRow K o e) :
      ∃ f i, Geometric (TableEdges K) e f i ∧ Limits (TableEdges K) e f i := by
    obtain ⟨_,_,r⟩ := rows o e k
    exact ⟨_,_,geometric_limits.mpr r.inputs⟩
  refine ⟨⟨unit _ _ _ _,?_,equal⟩,pop,results⟩
  intro o e k
  obtain ⟨_,_,g,_⟩ := results o e k
  exact ⟨_,_,g⟩

theorem initial_table : InitialTable K ↔ Completed K := by
  refine ⟨InitialTable.completed,?_⟩
  rintro ⟨h,pop,ready⟩
  refine ⟨pop,fun _ _ _ _ => h.unique,?_,h.fixed⟩
  intro o e k
  obtain ⟨_,_,g⟩ := ready o e k
  exact ⟨_,_,initial_rows.mpr (geometric_limits.mp g)⟩

theorem InitialTable.solution (a : InitialTable K) :
    ∃ e f i b, InitialRows (TableEdges K) e f i ∧ SupportedSeeds (TableEdges K) e f i ∧
    (Pole K ↔ b=false) ∧ Agree K (Dual (TableEdges K) e b) ∧
    Recovery (TableEdges K) e f ∧ Clear (TableEdges K) e ∧
    (∀ x y, AxisValue (TableEdges K) e (K x y)) ∧
    (∀ u x, Radial (TableEdges K) e u → Projective.Mark (TableEdges K) e x →
      AxisValue (TableEdges K) e (Projective.exponent (TableEdges K) e u x)) ∧
    ∀ s, InitialTable (Dual (TableEdges K) e s) ∧ (Pole (Dual (TableEdges K) e s) ↔ s=false) := by
  obtain ⟨x,y,z,k⟩ := a.1
  obtain ⟨o,e,b,row,tag,_⟩ := (a.2.2.2 x y z).mp k
  obtain ⟨f,i,r⟩ := a.2.2.1 o e row
  have j := r.inputs
  have p := panel_of_three j
  have eq := a.completed.1.replay row p b tag
  have clean : NoReturn (TableEdges K) e := no_return j
  refine ⟨e,f,i,b,r,supported_seeds.mp j,tag.1 (p.clean_unit clean),eq,p.recover,
    p.clear_iff.mpr clean,?_,p.return_iff_values.mp clean,?_⟩
  · intro u v
    obtain ⟨w,rw,d,one⟩ := p.dual_value b u v
    exact ⟨w,rw,(eq _ _ _).mpr d,fun _ obs => one _ ((eq _ _ _).mp obs)⟩
  · intro s
    obtain ⟨g,sign⟩ := complete_of_dual j s (fun _ _ _ => Iff.rfl)
    exact ⟨initial_table.mpr g,sign⟩

/-- Uniqueness on one carrier for a given incidence relation, unit
and sign. There is no requirement that the auxiliary frames agree. -/
theorem determined (a : InitialTable K) (b : InitialTable L) :
    Agree K L ↔ Equivalent (TableEdges K) (TableEdges L) ∧
      (∃ e o u, ConstantRow K o e ∧ ConstantRow L u e) ∧ (Pole K ↔ Pole L) := by
  constructor
  · intro eq
    obtain ⟨x,y,z,k⟩ := a.1
    obtain ⟨o,e,_,c,_⟩ := (a.2.2.2 x y z).mp k
    exact ⟨eq.table,⟨e,o,o,c,(eq.row o e).mp c⟩,eq.pole⟩
  · rintro ⟨inc,⟨e,o,u,c,d⟩,poles⟩
    obtain ⟨j,_,_,s,_,g,tag,l⟩ := complete_output a.completed
    obtain ⟨k,_,_,t,_,h,tag',r⟩ := complete_output b.completed
    have ej := (g.unit e).mp ⟨o,c⟩
    have ek := (h.unit e).mp ⟨u,d⟩
    subst j k
    have both := tag.symm.trans (poles.trans tag')
    have sign : s=t := by
      cases s <;> cases t
      · rfl
      · exact (both.mp rfl).symm
      · exact both.mpr rfl
      · rfl
    subst t
    exact fun x y z => (l x y z).trans ((inc.dual _ _ _ _ _).trans (r x y z).symm)

#print axioms InitialRows.constraints
#print axioms InitialTable.completed
#print axioms initial_table
#print axioms InitialTable.solution
#print axioms determined
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
