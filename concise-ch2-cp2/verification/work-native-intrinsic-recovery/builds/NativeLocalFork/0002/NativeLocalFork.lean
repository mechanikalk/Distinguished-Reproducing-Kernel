import NativeStepSolution

/-! Construct a fork from the opposite of the unit and its lift by
one row. This needs neither projection nor scalar coordinates.
On a chart, two neighbors per nonempty row turn rectangle exclusion
into separation of nonempty rows. -/
set_option genInjectivity false
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (ChartMap Radial Times origin_iff)
open NativeSelection (vec_ext zeroVec)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

theorem PencilMoves.fork (p : PencilMoves Q e f) (r : Reflection Q e f i) : Fork Q := by
  obtain ⟨o,ho⟩ := r.origin
  have he : Radial Q e e := .inl rfl
  obtain ⟨u,h⟩ := p.solve ho he (zero_axis ho)
  have hu := ((p.vertical ho).mpr h).axes.2.1
  have hz : Times Q e f u o o := ⟨u,e,p.on_axis hu ho,p.on_axis he ho,hu⟩
  have hit : Q u e := by
    obtain ⟨_,fixe,_,_,test⟩ := r
    apply (test e u he hu).mpr
    rw [fixe]
    exact ⟨u,p.transport_ray ho (p.commute ho (p.plus_zero he ho)) (p.plus_zero hu ho) hz,o,ho,h⟩
  obtain ⟨_,z,k,hz,hk,_⟩ := p.commute ho h
  refine ⟨u,z,e,?_,hit,(hz.2.2.1 e he).mp hit⟩
  rintro rfl
  have eq : u=o := p.single ho ⟨hu,u,k,hz,hk,fun _ _ => Iff.rfl⟩ (p.commute ho h)
  exact ho e (eq ▸ hit)

def RowSeparation (Q : X → X → Prop) :=
  ∀ x y, x≠y → (∀ z, Q x z ↔ Q y z) → ¬ ∃ z, Q x z

theorem separation_of_neighbors (hb : ¬ Box Q)
    (two : ∀ x, (∃ z, Q x z) → ∃ a b, a≠b ∧ Q x a ∧ Q x b) : RowSeparation Q := by
  intro x y hxy eq hx
  obtain ⟨a,b,hab,ha,hb'⟩ := two x hx
  exact hb ⟨x,y,a,b,hxy,hab,ha,(eq a).mp ha,hb',(eq b).mp hb'⟩

theorem chart_neighbors (C : ChartMap Q) (x : X) (hx : ∃ z, Q x z) :
    ∃ a b, a≠b ∧ Q x a ∧ Q x b := by
  let l := asRelabel C
  obtain ⟨v,rfl⟩ := l.onto x
  have hv : v≠zeroVec 2 := by
    intro h
    obtain ⟨z,hz⟩ := hx
    exact (l.origin v).mp ((origin_iff v).mpr (h.trans (vec_ext _ _ rfl rfl))) z hz
  obtain ⟨a,b,hn,ha,hb⟩ := polar_neighbors v hv
  exact ⟨l.send a,l.send b,fun h => hn (l.inj h),(l.respects _ _).mp ha,(l.respects _ _).mp hb⟩

theorem chart_separation (C : ChartMap Q) : RowSeparation Q :=
  separation_of_neighbors (asRelabel C).polarLimits.noBox (chart_neighbors C)

/-- The loopless complete relation on four points separates rows
and has a rectangle, even though each row has three neighbors. -/
theorem separated_box : RowSeparation (@Ne (Bool × Bool)) ∧ Box (@Ne (Bool × Bool)) :=
  ⟨fun x _ h eq _ => (eq x).mpr (Ne.symm h) rfl,
    ⟨(false,false),(false,true),(true,false),(true,true),
      by decide,by decide,by decide,by decide,by decide,by decide⟩⟩

#print axioms PencilMoves.fork
#print axioms RowSeparation
#print axioms separation_of_neighbors
#print axioms chart_neighbors
#print axioms chart_separation
#print axioms separated_box
end Concise.NativeIncidenceDiagram
