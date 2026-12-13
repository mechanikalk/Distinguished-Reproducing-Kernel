import NativeAreaBase

/-! Interchanging arguments conjugates the labels of both signed
tables. It preserves the constant rows and the zero-output tests. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Conjugate)
open PencilMoves (signed_axis product_axis zero_axis)
variable {X : Type} {Q : X → X → Prop} {e f i x y z w u v : X}
variable {K : X → X → X → Prop} {S : X → X → Prop}

def Transposed (K : X → X → X → Prop) (x y z : X) := K y x z

variable (p : ReciprocalPanel Q e f i)
include p

theorem transpose_cube (cx : Conjugate Q e f x y) (cz : Conjugate Q e f z w)
    (cube : Cube Q e x z) : Cube Q e y w := by
  obtain ⟨_,l,r,_⟩ := p.toPanel
  obtain ⟨_,sq,out⟩ := cube
  have m := (p.times_iff _ _ _).mp sq
  obtain ⟨_,c⟩ := l.conjugate_exists r (product_axis m)
  exact ⟨_,(p.times_iff _ _ _).mpr ((l.conj_times r cx cx c).mp m),
    (p.times_iff _ _ _).mpr ((l.conj_times r c cx cz).mp ((p.times_iff _ _ _).mp out))⟩

theorem transpose_dual {b : Bool} (cz : Conjugate Q e f z w)
    (k : Dual Q e b x y z) : Dual Q e b y x w := by
  obtain ⟨_,l,r,_⟩ := p.toPanel
  obtain ⟨_,form,value⟩ := k
  have h := (p.form_iff _ _ _ _).mp form
  obtain ⟨_,c⟩ := l.conjugate_exists r (signed_axis h)
  refine ⟨_,(p.form_iff _ _ _ _).mpr (p.signed_hermitian h c),?_⟩
  cases b
  · obtain ⟨d,dc,read⟩ := value
    obtain ⟨_,hd⟩ := l.conjugate_exists r (show Radial Q e d by
      obtain ⟨_,_,out⟩ := dc
      exact product_axis ((p.times_iff _ _ _).mp out))
    refine ⟨_,transpose_cube p c hd dc,?_⟩
    rcases read with both|inv
    · obtain ⟨g,_,_,act⟩ := l.conj_map r
      exact .inl ⟨act hd ▸ (g.origin d).mp both.1,act cz ▸ (g.origin z).mp both.2⟩
    · exact .inr ((p.inverse_iff _ _).mpr ((l.conj_inverse r hd cz).mp ((p.inverse_iff _ _).mp inv)))
  · exact transpose_cube p c cz value

variable (b : Bool) (a : Agree K (Dual Q e b))
include b a

theorem transpose_label (cz : Conjugate Q e f z w) (x y : X) :
    K x y z ↔ Transposed K x y w :=
  (a _ _ _).trans (Iff.trans
    ⟨transpose_dual p cz,transpose_dual p (p.moves.conj_involutive p.reflection p.projection p.no_box cz)⟩
    (a y x w).symm)

theorem transpose_value (x y : X) : AxisValue Q e (Transposed K x y) := by
  obtain ⟨z,r,h,one⟩ := p.dual_value b y x
  exact ⟨z,r,(a _ _ _).mpr h,fun _ g => one _ ((a _ _ _).mp g)⟩

theorem transpose_star (k : K x y z) (l : Transposed K x y w) : Conjugate Q e f z w := by
  obtain ⟨_,r,h,_⟩ := p.dual_value b x y
  have rz := p.dual_unique h ((a x y z).mp k) ▸ r
  obtain ⟨_,cz⟩ := p.moves.conjugate_exists p.reflection (show Radial Q e z from rz)
  have eq := p.dual_unique ((a y x _).mp ((transpose_label p b a cz x y).mp k)) ((a y x w).mp l)
  exact eq ▸ cz

theorem transpose_constant (x z : X) :
    ConstantRow (Transposed K) x z ↔ Origin Q x ∧ z=e := by
  obtain ⟨o,ho⟩ := p.incidence.origin
  have rev := transpose_label p b a (p.moves.conj_unit p.reflection)
  have row := (a.row x e).trans (p.dual_constant b x e)
  constructor
  · intro k
    obtain rfl := p.dual_unique ((a o x z).mp (k o)) (p.dual_one b ho (p.zero_pair ho x))
    exact row.mp fun y => (rev x y).mpr (k y)
  · rintro ⟨hx,rfl⟩ y
    exact (rev x y).mp (row.mpr ⟨hx,rfl⟩ y)

theorem transpose_rows (x z : X) :
    ConstantRow K x z ↔ ConstantRow (Transposed K) x z :=
  (a.row x z).trans ((p.dual_constant b x z).trans (transpose_constant p b a x z).symm)

theorem transpose_kernel : Equivalent (KernelEdges K) (KernelEdges (Transposed K)) := by
  intro x y
  apply exists_congr
  intro z
  apply exists_congr
  intro t
  have row := transpose_rows p b a z t
  have change (c : ConstantRow (Transposed K) z t) : K x y z ↔ Transposed K x y z := by
    have hz := ((transpose_constant p b a _ _).mp c).1
    obtain ⟨_,cz⟩ := p.moves.conjugate_exists p.reflection (zero_axis hz)
    obtain ⟨g,_,_,act⟩ := p.moves.conj_map p.reflection
    obtain rfl := p.moves.zero_unique (act cz ▸ (g.origin z).mp hz) hz
    exact transpose_label p b a cz x y
  exact ⟨fun h => ⟨(change (row.mp h.2)).mp h.1,row.mp h.2⟩,
    fun h => ⟨(change h.2).mpr h.1,row.mpr h.2⟩⟩

theorem transpose_pole : Pole K ↔ Pole (Transposed K) :=
  exists_congr fun o => exists_congr fun t =>
    and_congr (transpose_rows p b a o t) (transpose_kernel p b a t t)

theorem transpose_edges : Equivalent (TableEdges K) (TableEdges (Transposed K)) := by
  have k := transpose_kernel p b a
  have pole := transpose_pole p b a
  exact fun x y => or_congr (and_congr pole (k.negative x y)) (and_congr (not_congr pole) (k x y))

theorem transpose_incidence : Equivalent Q (TableEdges (Transposed K)) :=
  fun x y => (p.table_edges b x y).trans ((a.table x y).symm.trans (transpose_edges p b a x y))

#print axioms transpose_cube
#print axioms transpose_dual
#print axioms transpose_label
#print axioms transpose_value
#print axioms transpose_star
#print axioms transpose_constant
#print axioms transpose_rows
#print axioms transpose_kernel
#print axioms transpose_pole
#print axioms transpose_edges
#print axioms transpose_incidence
end Concise.NativeIncidenceDiagram.LocalBook.Profile.AreaLaw
