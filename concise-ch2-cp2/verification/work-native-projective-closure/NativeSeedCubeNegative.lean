import NativeSeedCube

/-! In the reciprocal table, zero outputs detect pairing equal to
the unit. Translating to the opposite point exchanges this test with
incidence. The auxiliary relation has the same radial tests and admits
the same intrinsic sums, so the opposite can be read from that table. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Pairing AddPoint Same)
open PencilMoves (zero_axis product_axis signed_axis gram_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z w a b c d u v k t : X} {s : Bool}

/-- The reciprocal table supplies all the predicates in this test. -/
def NegativeEdges (K : X → X → X → Prop) (x y : X) :=
  let R := KernelEdges K
  ∃ o u, Origin R o ∧ IntrinsicSum R x u o ∧ R u y

namespace ReciprocalPanel
variable (h : ReciprocalPanel Q e f i)
include h

theorem opposite_pair (ho : Origin Q o) (g : AddPoint Q e f x u o) (y : X) :
    Q x y ↔ Pairing Q e f u y e := by
  obtain ⟨_,p,r,pr⟩ := h.toPanel
  obtain ⟨_,ax⟩ := p.pairing_exists r pr x y
  obtain ⟨_,au⟩ := p.pairing_exists r pr u y
  have total := p.gram_add r pr h.no_box g ax au (h.zero_pair ho y)
  apply (h.toPanel.edge ax).trans
  constructor
  · rintro ⟨_,hw,add⟩
    have eq := p.cancel ho total (p.commute ho (p.zero_unique hw ho ▸ add))
    exact eq ▸ au
  · intro unit
    have eq := p.pairing_unique r pr au unit
    exact ⟨o,ho,eq ▸ p.commute ho total⟩

theorem negative_constant (x z : X) :
    ConstantRow (Dual Q e false) x z ↔ Origin Q x ∧ z=e := by
  constructor
  · intro row
    obtain ⟨o,ho⟩ := h.reflection.origin
    have eq := h.dual_unique (row _) (h.dual_one false ho (h.pair_zero ho x))
    refine ⟨?_,eq⟩
    intro y hit
    obtain ⟨v,add⟩ := h.moves.point_solve h.reflection y o
    have pole := (h.opposite_pair ho add x).mp ((h.symmetric x y).mp hit)
    have rev := h.hermitian pole (h.moves.conj_unit h.reflection)
    exact h.incidence.unit (eq ▸ (h.negative_zero (row v)).mpr rev)
  · rintro ⟨hx,rfl⟩ y
    exact h.dual_one false hx (h.zero_pair hx y)

theorem negative_pole (x y : X) :
    KernelEdges (Dual Q e false) x y ↔ Pairing Q e f x y e := by
  constructor
  · rintro ⟨_,_,g,row⟩
    exact (h.negative_zero g).mp ((h.negative_constant _ _).mp row).1
  · intro pole
    obtain ⟨_,_,g,_⟩ := h.dual_value false x y
    exact ⟨_,e,g,(h.negative_constant _ _).mpr ⟨(h.negative_zero g).mpr pole,rfl⟩⟩

theorem opposite_row (ho : Origin Q o) (g : AddPoint Q e f x u o) (y : X) :
    Q x y ↔ KernelEdges (Dual Q e false) u y :=
  (h.opposite_pair ho g y).trans (h.negative_pole _ _).symm

theorem opposite_column (ho : Origin Q o) (g : AddPoint Q e f y v o) (x : X) :
    Q x y ↔ KernelEdges (Dual Q e false) x v := by
  have ce := h.moves.conj_unit h.reflection
  apply (h.symmetric x y).trans
  apply (h.opposite_pair ho g x).trans
  exact Iff.trans ⟨fun a => h.hermitian a ce,fun b => h.hermitian b ce⟩
    (h.negative_pole x v).symm

theorem negative_origin (x : X) : Origin (KernelEdges (Dual Q e false)) x ↔ Origin Q x := by
  obtain ⟨o,ho⟩ := h.reflection.origin
  constructor
  · intro zero y edge
    obtain ⟨_,add⟩ := h.moves.point_solve h.reflection y o
    exact zero _ ((h.opposite_column ho add _).mp edge)
  · intro zero y edge
    obtain ⟨_,add⟩ := h.moves.point_solve h.reflection y o
    exact zero _ ((h.opposite_column ho (h.moves.point_comm h.reflection add) _).mpr edge)

theorem negative_radial (x y : X) :
    Radial (KernelEdges (Dual Q e false)) x y ↔ Radial Q x y := by
  obtain ⟨o,ho⟩ := h.reflection.origin
  apply or_congr Iff.rfl
  apply not_congr
  constructor
  · rintro ⟨z,u,v⟩
    obtain ⟨_,add⟩ := h.moves.point_solve h.reflection z o
    have col := h.opposite_column ho (h.moves.point_comm h.reflection add)
    exact ⟨_,(col _).mpr u,(col _).mpr v⟩
  · rintro ⟨z,u,v⟩
    obtain ⟨_,add⟩ := h.moves.point_solve h.reflection z o
    have col := h.opposite_column ho add
    exact ⟨_,(col _).mp u,(col _).mp v⟩

theorem negative_same (nk : ¬ Origin Q k) (x y : X) :
    Same (KernelEdges (Dual Q e false)) k x y ↔ Same Q k x y := by
  obtain ⟨o,ho⟩ := h.reflection.origin
  obtain ⟨u,au⟩ := h.moves.point_solve h.reflection x o
  obtain ⟨v,av⟩ := h.moves.point_solve h.reflection y o
  have x' := h.moves.point_comm h.reflection au
  have y' := h.moves.point_comm h.reflection av
  constructor
  · intro same
    apply h.subtract_probes nk _ ident x' y'
    intro t rt
    exact (h.opposite_row ho x' t).trans
      ((same t ((h.negative_radial k t).mpr rt)).trans (h.opposite_row ho y' t).symm)
  · intro same t rt
    have opp := h.subtract_probes nk same ident au av
    exact (h.opposite_row ho x' t).symm.trans
      ((opp t ((h.negative_radial k t).mp rt)).trans (h.opposite_row ho y' t))

theorem negative_shifts (T : X → X → X → Prop) :
    ProbeSum (KernelEdges (Dual Q e false)) T ↔ ProbeSum Q T := by
  constructor
  · intro g
    refine ⟨g.total,fun zero => g.zero ((h.negative_origin _).mpr zero),?_⟩
    intro k x u y v z w nk left right s t
    have test := h.negative_same nk
    exact (test _ _).mp (g.compatible (fun zero => nk ((h.negative_origin _).mp zero))
      ((test _ _).mpr left) ((test _ _).mpr right) s t)
  · intro g
    refine ⟨g.total,fun zero => g.zero ((h.negative_origin _).mp zero),?_⟩
    intro k x u y v z w nk left right s t
    have nz : ¬ Origin Q k := fun zero => nk ((h.negative_origin _).mpr zero)
    have test := h.negative_same nz
    exact (test _ _).mpr (g.compatible nz ((test _ _).mp left) ((test _ _).mp right) s t)

theorem negative_sum (x y z : X) :
    IntrinsicSum (KernelEdges (Dual Q e false)) x y z ↔ AddPoint Q e f x y z :=
  (exists_congr fun T => and_congr (h.negative_shifts T) Iff.rfl).trans
    (h.incidence.intrinsic_sum h.movements x y z).symm

theorem negative_edges (x y : X) : Q x y ↔ NegativeEdges (Dual Q e false) x y := by
  constructor
  · intro edge
    obtain ⟨o,ho⟩ := h.reflection.origin
    obtain ⟨u,add⟩ := h.moves.point_solve h.reflection x o
    exact ⟨o,u,(h.negative_origin _).mpr ho,(h.negative_sum _ _ _).mpr add,
      (h.opposite_row ho add _).mp edge⟩
  · rintro ⟨_,_,zero,add,edge⟩
    exact (h.opposite_row ((h.negative_origin _).mp zero) ((h.negative_sum _ _ _).mp add) _).mpr edge

#print axioms NegativeEdges
#print axioms opposite_pair
#print axioms negative_constant
#print axioms negative_pole
#print axioms opposite_row
#print axioms opposite_column
#print axioms negative_origin
#print axioms negative_radial
#print axioms negative_same
#print axioms negative_shifts
#print axioms negative_sum
#print axioms negative_edges

end ReciprocalPanel
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

