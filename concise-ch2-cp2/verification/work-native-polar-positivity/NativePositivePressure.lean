import NativePositiveTable

/-! Recover the original premises without assuming a checker, a table
or a valuation. The three implications quantify over geometric tests.
The fork only has to supply the grid. Separation of rows, the numeral
steps and the sparse tests are consequences. -/
set_option genInjectivity false
set_option maxHeartbeats 3100000
namespace Concise.NativeIncidenceDiagram.LocalBook
open NativeIncidencePlane (Origin Radial Plus Numeral)
open NativeClosureProof (Models)
variable {X : Type} {Q : X → X → Prop} {e f i : X}

def Pressure (Q : X → X → Prop) (e f i : X) :=
  (Fork Q → LeanPencils Q e f) ∧
  (LeanPencils Q e f → ¬ Box Q ∧ PointTests Q e f i) ∧
  (¬ Box Q → PencilMoves Q e f ∧ Reflection Q e f i ∧ Projection Q e f)

namespace Pressure
variable (h : Pressure Q e f i)
include h

theorem no_box : ¬ Box Q :=
  fun b => (h.2.1 (h.1 (box_fork b))).1 b

theorem moves : PencilMoves Q e f := (h.2.2 h.no_box).1

theorem reflection : Reflection Q e f i := (h.2.2 h.no_box).2.1

theorem projection : Projection Q e f := (h.2.2 h.no_box).2.2

theorem limits : PointTests Q e f i := (h.2.1 h.moves.grid).2

theorem separation : RowSeparation Q := by
  intro x y ne eq
  obtain ⟨_,_,hx⟩ := h.moves.grid.cover x
  obtain ⟨_,_,hy⟩ := h.moves.grid.cover y
  obtain ⟨rfl,rfl⟩ := (h.moves.row_labels h.reflection h.projection h.no_box hx hy).mp eq
  exact False.elim (h.moves.grid_not_distinct h.reflection h.projection h.no_box hx hy ne)

theorem point : PointGround Q e f i :=
  let ray := h.moves.full_rays h.reflection h.projection
  ⟨h.no_box,h.moves.grid,h.moves.drawings h.reflection ray,
    h.moves.units h.reflection ray,h.limits⟩

theorem step {m n : Nat} (le : PointNatLE Q e f m n) : PointNatLE Q e f m n.succ := by
  obtain ⟨x,hx,y,hy,t⟩ := le
  obtain ⟨o,ho⟩ := h.reflection.origin
  have p := h.moves
  have axis {k : Nat} {z : X} (g : Numeral Q e f k z) : Radial Q e z := by
    refine Nat.rec (motive := fun j => ∀ z, Numeral Q e f j z → Radial Q e z)
      (fun _ hz => PencilMoves.zero_axis hz) ?_ k z g
    rintro _ _ _ ⟨_,_,s⟩
    exact s.1
  obtain ⟨v,hv⟩ := p.sum_exists ho (axis hy) (.inl rfl)
  refine ⟨x,hx,v,⟨y,hy,hv⟩,.inr ?_⟩
  rcases t with rfl|⟨k,z,hz,u⟩
  · exact ⟨0,e,⟨o,ho,p.commute ho (p.plus_zero (.inl rfl) ho)⟩,hv⟩
  · obtain ⟨w,hw⟩ := p.sum_exists ho (axis hz) (.inl rfl)
    exact ⟨k.succ,w,⟨z,hz,hw⟩,p.transport ho u hw hv⟩

theorem sparse : SparseTests Q e f i := by
  have l := h.limits
  refine ⟨?_,l.plus,l.times,l.hit⟩
  intro a ha
  obtain ⟨z,hz⟩ := l.finish ha
  refine ⟨id,z,?_,fun c hc => ?_⟩
  · intro n
    obtain ⟨x,hx⟩ := h.point.units.draw (.ofNat n)
    exact ⟨x,hx,x,hx,.inl rfl⟩
  · obtain ⟨m,hm⟩ := hz c hc
    exact ⟨m,fun n hn => ⟨hm n hn,hm n.succ (h.step hn)⟩⟩

theorem ground : LocalGround Q e f i :=
  ⟨h.separation,h.moves,h.reflection,h.projection,h.sparse⟩

/-- The twenty individual meanings follow before asking whether any
instruction is accepted. In particular no schema of rule validity is
an input to this implication. -/
theorem twenty (n : Nat) (hn : n<20) : readings Q e f i n := by
  have p := h.moves
  have r := h.reflection
  have s := h.projection
  have t := h.point
  have k := h.sparse
  have cluster : ClusterTests Q e f i :=
    ⟨k.thin,k.plus,k.times,h.limits.conjugate,k.hit⟩
  have val := And.intro (p.finite_readings r s) (p.relational_operators r s h.no_box)
  repeat' first
    | exact False.elim (Nat.not_lt_zero n hn)
    | (rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hn) with he|_
       · subst n
         first | exact p.row_representation r s h.no_box | exact p.radial_extensionality r
               | exact val | exact t | exact p.fork r | exact h.no_box | exact h.limits
               | exact t.integers | exact cluster | exact t.units | exact t.finite
               | exact p.full_rays r s | exact k | exact s | exact r | exact p.shear
               | exact p.rise | exact p.diagonal | exact p.grid | exact h.separation
       clear hn; rename_i hn)

theorem valid : Models (readings Q e f i) extended := by
  intro r hr _
  apply h.twenty
  unfold extended rules extra at hr
  repeat' (cases hr <;> first | decide | rename_i hr)

theorem three : Three Q e f i := by
  have u (n : Nat) (lt : n<17) : meaning Q e f i n :=
    (old_reading lt).mp (h.twenty n (Nat.lt_trans lt (by decide)))
  apply three_iff.mpr
  exact repairs_full.mpr (fun n => ⟨outside n,u n⟩)

#print axioms separation
#print axioms sparse
#print axioms ground
#print axioms twenty
#print axioms valid
#print axioms three
end Pressure

theorem pressure_iff : Pressure Q e f i ↔ Three Q e f i :=
  ⟨Pressure.three,fun h => ⟨fun _ => h.point.grid,fun _ => ⟨h.no_box,h.point.limits⟩,
    fun _ => ⟨h.ground.2.moves,h.ground.2.reflection,h.ground.2.projection⟩⟩⟩

#print axioms Pressure
#print axioms pressure_iff
end Concise.NativeIncidenceDiagram.LocalBook
