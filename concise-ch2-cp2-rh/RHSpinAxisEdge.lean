import RHSpinOnto

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- If y is silent along f, its answer is silent along e. This
    implication uses only paired reach at e and the comparison at f. -/
theorem spin_response (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (run : Contact.Reproduce Q e)
    (ff : Q f f) (fe : sx_quiet Q f e) (yv : TurnAt Q f e y v) (fy : sx_quiet Q f y) : sx_quiet Q e v := by
  intro t et vt
  obtain ⟨_,_,p,h⟩ := (contact_reach sym loop run (rw_align et)).resolve_left
    (fun z => z v (sym _ _ vt))
  obtain ⟨i,vi⟩ := p.2.1.2.1 v
  obtain ⟨b,fb⟩ := p.2.1.2.1 f
  have q := rb_shift_back (sc_swap sym p)
  have ie := (sc_swap sym p).2.2 vi h |>.mpr vt
  have by' := (spin_reference ff loop fe yv _ _ (repeat_paired.mpr q) i b vi fb).mp ie
  exact (spin_quiet sym).mp fy b (frame_direction.mpr (q.1.aligned fb)) (sym _ _ by')

/-- Off the first family of normalized tests, just one more
    comparison suffices. The partner of the scale taking e to y
    must take v to the row of j. -/
theorem spin_axis_edge (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (jj : Q j j) (p : sc_pair Q H G) (ey : H e y)
    (a : sc_pair Q A B) (fj : A f j) (fv : Contact.A Q f v)
    (xu : Contact.Match Q u j e x) (yv : Contact.Match Q v j e y) :
    Q x y ↔ Q u v := by
  obtain ⟨b,vb⟩ := p.2.1.1 v
  obtain ⟨c,ec⟩ := p.2.1.1 e
  have cy := sym _ _ ((p.2.2 ey ec).mp loop)
  have bj := (yv _ _ (repeat_paired.mpr (sc_swap sym p)) b c vb ec).mpr cy
  have fb := (p.2.1.2.2 vb f).mp (frame_direction.mp fv)
  have same := ge_touch ((a.1.2.2 fj b).mp (total_aligned_flip fb)) bj jj
  obtain ⟨i,ui⟩ := p.1.1 u
  have read := xu _ _ (repeat_paired.mpr p) i y ui ey
  exact (Iff.intro (sym x y) (sym y x)).trans
    (read.symm.trans ((rw_column sym same).symm.trans (p.2.2 ui vb).symm))

/-- The local tests at a single pair of marks and the one further
    reading force exact agreement on the whole table. -/
theorem spin_compare (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (total : ∀ x, ∃ u, TurnAt Q f e x u ∧
      ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x)
    (xu : TurnAt Q f e x u ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q u j e x)
    (yv : TurnAt Q f e y v ∧ ∀ j, TurnAt Q f e e j → Contact.Match Q v j e y) :
    Q x y ↔ Q u v := by
  rcases spin_visible sym loop run eq ff fe yv.1 with miss|hit
  · have ey := (spin_axis sym loop run eq fe).mp miss
    rcases contact_reach sym loop run (frame_direction.mp ey) with z|⟨_,_,p,h⟩
    · have blank : Origin Q v := fun t vt => (spin_quiet sym).mp yv.1.1 t
        (.inr (fun ⟨a,ya,_⟩ => z a ya)) vt
      exact ⟨fun q => (z x (sym _ _ q)).elim,fun q => (blank u (sym _ _ q)).elim⟩
    obtain ⟨reach,first,j,_,_,ej,jj,a,fj,_⟩ := spin_basis sym loop run ff fe eq total
    have proj := spin_project sym loop ff fe reach first (fun x => (total x).imp (fun _ r => r.1))
    have fv := spin_other_axis sym loop run eq fe reach proj (spin_response sym loop run ff fe yv.1 miss)
    exact spin_axis_edge sym loop jj p h a fj fv (xu.2 j ej) (yv.2 j ej)
  exact spin_edge sym ff loop fe xu.1 yv.1 hit

#print axioms spin_response
#print axioms spin_axis_edge
#print axioms spin_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
