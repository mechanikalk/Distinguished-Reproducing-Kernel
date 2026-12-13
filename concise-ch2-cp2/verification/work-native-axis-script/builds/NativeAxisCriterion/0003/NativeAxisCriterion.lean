import NativeAxisRecursion
import NativeAxisTests

/-! A single recursion distinguishes a unit step from the origin.
If a marked step returns there, its final value is the unit and its
initial value is the origin. The same step also makes an occupied
cell whose code is the origin. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Plus Times)
open PencilMoves (zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x : X}

def PointRecursion (Q : X → X → Prop) (e f : X) :=
  ∀ (init : X) (step : X → X → X → Prop),
    TotalStep Q e f (fun _ => True) step →
    ∃ R, Equations Q e f init step R ∧
      (∀ x, Mark Q e f x → ∃ a, R x a ∧ ∀ b, R x b → b=a) ∧
      ∀ S, Equations Q e f init step S → ∀ x a, S x a ↔ R x a

def UnitStep (e : X) (_ _ z : X) : Prop := z=e

private theorem unit_total : TotalStep Q e f (fun _ => True) (UnitStep e) :=
  fun _ _ _ _ => ⟨e,True.intro,rfl,fun _ g => g⟩

theorem unit_return (m : Mark Q e f x) (step : Plus Q e f x e o) :
    RecGraph Q e f o (UnitStep e) o e := by
  have prev : ∃ b, RecGraph Q e f o (UnitStep e) x b :=
    m (fun y => ∃ b, RecGraph Q e f o (UnitStep e) y b)
      (fun _ ho => ⟨o,RecGraph.zero ho⟩)
      (fun _ _ ⟨_,g⟩ s => ⟨e,g.next s rfl⟩)
  obtain ⟨_,g⟩ := prev
  exact g.next step rfl

variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (hb : ¬ Box Q)
include p

theorem return_cell (m : Mark Q e f x) (step : Plus Q e f x e o) (ho : Origin Q o) :
    Cell Q e f x e o := by
  have unit := (Mark.zero ho).step (p.commute ho (p.plus_zero (.inl rfl) ho))
  have zero : Times Q e f o o o :=
    ⟨o,e,p.on_axis (zero_axis ho) ho,p.on_axis (.inl rfl) ho,zero_axis ho⟩
  exact ⟨m,unit,o,o,x,step,zero,p.commute ho (p.plus_zero m.radial ho),step⟩

include r

theorem no_return_iff_unit (ho : Origin Q o) :
    NoReturn Q e f ↔ ¬ RecGraph Q e f o (UnitStep e) o e := by
  constructor
  · intro fresh g
    rcases g.cases with ⟨_,eq⟩|⟨_,_,prev,s,_⟩
    · exact p.unit_from_reflection r (eq.symm ▸ ho)
    · exact fresh _ _ prev.mark s ho
  · intro no x y m s hy
    exact no (unit_return m (p.zero_unique hy ho ▸ s))

private theorem no_return_of_equations (ho : Origin Q o)
    {R : X → X → Prop} (g : Equations Q e f o (UnitStep e) R) : NoReturn Q e f := by
  apply (no_return_iff_unit p r ho).mpr
  intro k
  have result := k.induction R (fun _ hy => (g.zero _ hy _).mpr rfl)
    (fun _ _ _ _ prev ih s v => (g.next _ _ prev.mark s _).mpr ⟨_,ih,v⟩)
  have eq := (g.zero _ ho _).mp result
  exact p.unit_from_reflection r (eq.symm ▸ ho)

include pr hb

theorem no_return_iff_unit_equations (ho : Origin Q o) :
    NoReturn Q e f ↔ ∃ R, Equations Q e f o (UnitStep e) R :=
  ⟨fun fresh => ⟨_,RecGraph.equations (i:=i) ⟨hb,p,r,pr,fresh⟩⟩,
    fun ⟨_,g⟩ => no_return_of_equations p r ho g⟩

theorem no_return_iff_equations :
    NoReturn Q e f ↔ ∀ (init : X) (step : X → X → X → Prop),
      ∃ R, Equations Q e f init step R := by
  refine ⟨fun fresh _ _ => ⟨_,RecGraph.equations (i:=i) ⟨hb,p,r,pr,fresh⟩⟩,?_⟩
  obtain ⟨o,ho⟩ := r.origin
  exact fun g => (no_return_iff_unit_equations p r pr hb ho).mpr (g o (UnitStep e))

theorem no_return_iff_recursion :
    NoReturn Q e f ↔ PointRecursion Q e f := by
  constructor
  · intro fresh init step total
    have g : Frame Q e f i := ⟨hb,p,r,pr,fresh⟩
    obtain ⟨R,eq,values,unique⟩ :=
      RecGraph.recursion g (init:=init) (allowed:=fun _ => True) True.intro total
    refine ⟨R,eq,?_,unique⟩
    intro x mx
    obtain ⟨a,_,out,one⟩ := values x mx
    exact ⟨a,out,one⟩
  · intro recurs
    obtain ⟨o,ho⟩ := r.origin
    obtain ⟨_,eq,_⟩ := recurs o (UnitStep e) unit_total
    exact no_return_of_equations p r ho eq

theorem no_return_iff_values :
    NoReturn Q e f ↔ ∀ (init : X) (step : X → X → X → Prop),
      TotalStep Q e f (fun _ => True) step → ∀ x, Mark Q e f x →
        ∃ a, RecGraph Q e f init step x a ∧ ∀ b, RecGraph Q e f init step x b → b=a := by
  constructor
  · intro fresh init step total x m
    have g : Frame Q e f i := ⟨hb,p,r,pr,fresh⟩
    obtain ⟨a,_,out,one⟩ :=
      RecGraph.value g (init:=init) (allowed:=fun _ => True) True.intro total m
    exact ⟨a,out,one⟩
  · intro vals
    obtain ⟨o,ho⟩ := r.origin
    obtain ⟨a,_,unique⟩ := vals o (UnitStep e) unit_total o (Mark.zero ho)
    apply (no_return_iff_unit p r ho).mpr
    intro g
    have eq := (unique e g).trans (unique o (RecGraph.zero ho)).symm
    exact p.unit_from_reflection r (eq.symm ▸ ho)

theorem no_return_iff_cells :
    NoReturn Q e f ↔ ∀ x y o, Cell Q e f x y o → ¬ Origin Q o :=
  ⟨fun fresh _ _ _ c => c.fresh (i:=i) ⟨hb,p,r,pr,fresh⟩,
    fun g _ _ m s ho => g _ _ _ (return_cell p m s ho) ho⟩

theorem no_return_iff_empty :
    NoReturn Q e f ↔ ∀ o, Origin Q o → ∀ x, ¬ Hit Q e f x o := by
  refine ⟨fun fresh _ ho _ => hit_empty (i:=i) ⟨hb,p,r,pr,fresh⟩ ho,?_⟩
  intro empty x o m s ho
  have mul := p.times_one r (zero_axis ho)
  have signal : EqualSignal Q e f x x e :=
    ⟨o,e,o,o,ho,p.plus_zero m.radial ho,mul,mul,p.commute ho (p.plus_zero (.inl rfl) ho)⟩
  exact empty o ho x (fun _ first _ => first _ _ _ (return_cell p m s ho) signal)

#print axioms PointRecursion
#print axioms unit_total
#print axioms unit_return
#print axioms return_cell
#print axioms no_return_iff_unit
#print axioms no_return_of_equations
#print axioms no_return_iff_unit_equations
#print axioms no_return_iff_equations
#print axioms no_return_iff_recursion
#print axioms no_return_iff_values
#print axioms no_return_iff_cells
#print axioms no_return_iff_empty
end Concise.NativeIncidenceDiagram.LocalBook.Axis
