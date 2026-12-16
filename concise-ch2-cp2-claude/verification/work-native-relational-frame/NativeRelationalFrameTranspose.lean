import NativeProjectiveBalanceDual

/-! Transposition respects the whole set of labels at every cell. On
either signed table it acts by the axial adjoint. In particular every
marked label is unchanged when the two arguments are exchanged. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
open Seed Generation
open NativeIncidencePlane (Origin)
open PencilMoves (product_axis)
variable {X : Type} {Q : X → X → Prop} {K : X → X → X → Prop}
variable {e f o x y z w : X} {s : Bool}

def Transpose (K : X → X → X → Prop) :=
  ∀ x y u v, (∀ z, K x y z ↔ K u v z) → ∀ z, K y x z ↔ K v u z

theorem transpose_swap (d : Transpose K) (o : X) : Swap K o :=
  fun _ _ h => ⟨h.cols,h.rows,h.right,h.left,fun nx my => d _ _ _ _ (h.labels my nx)⟩

theorem transpose_cube (p : Spine Q e f o) (adj : Adjoint Q e f x y) (h : Cube Q e x z) :
    ∃ w, Cube Q e y w ∧ Adjoint Q e f z w := by
  obtain ⟨_,sq,cu⟩ := h
  obtain ⟨_,b⟩ := p.product adj.1 adj.1
  obtain ⟨_,c⟩ := p.product (product_axis b) adj.1
  obtain ⟨_,d⟩ := p.product adj.1 (product_axis b)
  obtain rfl := p.mul_assoc b b c d
  have mul := p.incidence.projective_times p.moves
  have j := adj.product p adj ((mul _ _ _).mp sq) b
  exact ⟨_,⟨_,(mul _ _ _).mpr b,(mul _ _ _).mpr c⟩,
    j.product p adj ((mul _ _ _).mp cu) d⟩

theorem transpose_inverse (p : Spine Q e f o) (adj : Adjoint Q e f x y)
    (h : ReverseLabel Q e x z) : ∃ w, ReverseLabel Q e y w ∧ Adjoint Q e f z w := by
  rcases h with ⟨hx,hz⟩|h
  · obtain rfl := p.pin hx
    obtain rfl := p.pin hz
    obtain rfl := adjoint_unique p adj (adjoint_zero p)
    exact ⟨_,.inl ⟨p.origin,p.origin⟩,adjoint_zero p⟩
  have mul := p.incidence.projective_times p.moves
  have xz := (mul _ _ _).mp h
  obtain ⟨_,j⟩ := adjoint_exists p (product_axes xz).2
  exact ⟨_,reverse_label_back p (.inr ((mul _ _ _).mpr (adj.inverse p j xz))),j⟩

theorem transpose_entry (p : Spine Q e f o) (v : Agree K (Dual Q e s)) (k : K x y z) :
    ∃ w, K y x w ∧ Adjoint Q e f z w := by
  obtain ⟨_,g,h⟩ := (v x y z).mp k
  obtain ⟨_,_,t,_⟩ := form_value p s y x
  have adj := form_hermitian p g t
  cases s
  · obtain ⟨_,cu,r⟩ := h
    obtain ⟨_,a,b⟩ := transpose_cube p adj cu
    obtain ⟨_,u,j⟩ := transpose_inverse p b r
    exact ⟨_,(v y x _).mpr ⟨_,t,_,a,u⟩,j⟩
  · obtain ⟨_,a,j⟩ := transpose_cube p adj h
    exact ⟨_,(v y x _).mpr ⟨_,t,a⟩,j⟩

theorem transpose_label (p : Spine Q e f o) (v : Agree K (Dual Q e s))
    (j : Adjoint Q e f z w) : K x y z ↔ K y x w := by
  constructor
  · intro k
    obtain ⟨_,h,g⟩ := transpose_entry p v k
    exact adjoint_unique p g j ▸ h
  · intro k
    obtain ⟨_,h,g⟩ := transpose_entry p v k
    exact adjoint_unique p g (j.reverse p) ▸ h

theorem transpose_signed (p : Spine Q e f o) (v : Agree K (Dual Q e s)) :
    Transpose K := by
  intro x y u r same z
  constructor
  · intro k
    obtain ⟨t,h,g⟩ := transpose_entry p v k
    exact (transpose_label p v g).mpr ((same t).mp h)
  · intro k
    obtain ⟨t,h,g⟩ := transpose_entry p v k
    exact (transpose_label p v g).mpr ((same t).mpr h)

theorem transpose_datum (d : Datum K e f o) : Transpose K :=
  transpose_signed d.spine (datum_iff.mp d).2.2.2

theorem transpose_origin (d : Datum K e f o) (x y : X) : K x y o ↔ K y x o :=
  transpose_label d.spine (datum_iff.mp d).2.2.2 (adjoint_zero d.spine)

theorem transpose_mark (d : Datum K e f o) (m : Projective.Mark (KernelEdges K) e z)
    (x y : X) : K x y z ↔ K y x z :=
  transpose_label d.spine (datum_iff.mp d).2.2.2 (mark_fixed d.spine m)

#print axioms Transpose
#print axioms transpose_swap
#print axioms transpose_cube
#print axioms transpose_inverse
#print axioms transpose_entry
#print axioms transpose_label
#print axioms transpose_signed
#print axioms transpose_datum
#print axioms transpose_origin
#print axioms transpose_mark
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational
