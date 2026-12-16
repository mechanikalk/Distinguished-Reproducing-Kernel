import SignedMeasure
import RowAreaReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Evaluate the homogeneous form at the affine unit, retaining its sign. -/
theorem hs_affine (w : rw_marked Q e o f M D P) :
    hs_pair Q e o sign e x e y r ↔
      ∃ a b, ap_value Q e o x y a ∧ hs_sign Q o sign a b ∧ IntrinsicSum Q e b r := by
  constructor
  · rintro ⟨_,_,a,b,ei,m,xy,ab,sum⟩
    have ie := am_star_congr w ei am_star_one am_refl
    have ue := am_congr w m am_one_left am_refl ie
    exact ⟨a,b,xy,ab,(ag_rows w ue am_refl am_refl).mp sum⟩
  rintro ⟨a,b,xy,ab,sum⟩
  exact ⟨e,e,a,b,am_star_one,am_one_left,xy,ab,sum⟩

def hs_cube (Q : X → X → Prop) (e o r z : X) :=
  ∃ t, am_mul Q e o r r t ∧ am_mul Q e o r t z

theorem hs_cube_zero (w : rw_marked Q e o f M D P) (h : hs_cube Q e o r z) :
    SameRow Q z o ↔ SameRow Q r o := by
  obtain ⟨_,sq,p⟩ := h
  exact ⟨fun zero => ((am_zero w p).mp zero).elim id
    (fun s => ((am_zero w sq).mp s).elim id id),
    fun zero => (am_zero w p).mpr (.inl zero)⟩

theorem hs_compact (w : rw_marked Q e o f M D P) :
    ac_compact Q e o x y z ↔ ∃ r, hs_pair Q e o true e x e y r ∧ hs_cube Q e o r z := by
  constructor
  · rintro ⟨a,xy,r,t,ea,sq,p⟩
    exact ⟨r,(hs_affine w).mpr ⟨a,a,xy,am_refl,ea⟩,t,sq,p⟩
  rintro ⟨r,h,t,sq,p⟩
  obtain ⟨a,b,xy,ab,eb⟩ := (hs_affine w).mp h
  exact ⟨a,xy,r,t,(ag_rows w am_refl (am_rev ab) am_refl).mp eb,sq,p⟩

theorem hs_partner (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y z ↔
      ∃ r t, hs_pair Q e o false e x e y r ∧ hs_cube Q e o r t ∧ ac_recip Q e o t z := by
  constructor
  · rintro ⟨a,b,t,xy,ab,⟨r,u,eb,sq,p⟩,inv⟩
    exact ⟨r,t,(hs_affine w).mpr ⟨a,b,xy,ab,eb⟩,⟨u,sq,p⟩,inv⟩
  rintro ⟨r,t,h,⟨u,sq,p⟩,inv⟩
  obtain ⟨a,b,xy,ab,eb⟩ := (hs_affine w).mp h
  exact ⟨a,b,t,xy,ab,⟨r,u,eb,sq,p⟩,inv⟩

/-- Equivalence to the existing observation-based solution at the same
    mark. Both tables use one signed pairing and the same arithmetic. -/
theorem hs_return :
    rax_solution Q e K L ↔ ∃ o f M D P, rw_marked Q e o f M D P ∧
      (∀ x y z, K x y z ↔ ∃ r, hs_pair Q e o true e x e y r ∧ hs_cube Q e o r z) ∧
      (∀ x y z, L x y z ↔ ∃ r t, hs_pair Q e o false e x e y r ∧
        hs_cube Q e o r t ∧ ac_recip Q e o t z) := by
  refine Iff.trans (rax_solution_iff.trans au_criterion) ?_
  constructor
  · rintro ⟨o,f,M,D,P,w,h,g⟩
    exact ⟨o,f,M,D,P,w,fun x y z => (h x y z).trans (hs_compact w),
      fun x y z => (g x y z).trans (hs_partner w)⟩
  rintro ⟨o,f,M,D,P,w,h,g⟩
  exact ⟨o,f,M,D,P,w,fun x y z => (h x y z).trans (hs_compact w).symm,
    fun x y z => (g x y z).trans (hs_partner w).symm⟩

theorem hs_compact_zero (w : rw_marked Q e o f M D P) :
    ac_compact Q e o x y o ↔ hs_pair Q e o true e x e y o := by
  refine Iff.trans (hs_compact w) ?_
  constructor
  · rintro ⟨_,h,p⟩
    exact (hs_zero w h).mp ((hs_cube_zero w p).mp am_refl)
  exact fun h => ⟨o,h,o,am_zero_left,am_zero_left⟩

theorem hs_partner_zero (w : rw_marked Q e o f M D P) :
    ac_partner Q e o x y o ↔ hs_pair Q e o false e x e y o := by
  refine Iff.trans (hs_partner w) ?_
  constructor
  · rintro ⟨_,_,h,p,inv⟩
    exact (hs_zero w h).mp ((hs_cube_zero w p).mp ((ac_recip_zero w inv).mp am_refl))
  exact fun h => ⟨o,o,h,⟨o,am_zero_left,am_zero_left⟩,.inl ⟨am_refl,am_refl⟩⟩

/-- A criterion directly on the cells of either returned table. -/
def hs_cells (Q : X → X → Prop) (e o : X) (sign : Bool) (K : X → X → X → Prop) :=
  ∀ x y, ((∃ q t, hs_read Q e o sign e x e y q t) ↔ (¬ K x x o) ∧ (¬ K y y o)) ∧
    ∀ q t, hs_read Q e o sign e x e y q t →
      (SameRow Q t o ↔ K x y o) ∧ (SameRow Q q e ↔ K x y o)

theorem hs_cells_of (w : rw_marked Q e o f M D P)
    (h : ∀ x y, K x y o ↔ hs_pair Q e o sign e x e y o) : hs_cells Q e o sign K := by
  intro x y
  constructor
  · refine Iff.trans (hs_domain w am_unit am_unit) ?_
    exact ⟨fun n => ⟨fun k => n.1 ((h x x).mp k),fun k => n.2 ((h y y).mp k)⟩,
      fun n => ⟨fun z => n.1 ((h x x).mpr z),fun z => n.2 ((h y y).mpr z)⟩⟩
  intro q t read
  obtain ⟨_,_,_,zero,one⟩ := hs_laws w read
  exact ⟨zero.trans (h x y).symm,one.trans (h x y).symm⟩

theorem hs_faces (s' : rax_solution Q e K L) :
    ∃ o f M D P, rw_marked Q e o f M D P ∧ hs_cells Q e o true K ∧ hs_cells Q e o false L ∧
      ∀ x y, K x y o → ¬ L x y o := by
  obtain ⟨o,f,M,D,P,w,h,g⟩ := au_criterion.mp (rax_solution_iff.mp s')
  exact ⟨o,f,M,D,P,w,hs_cells_of w (fun x y => (h x y o).trans (hs_compact_zero w)),
    hs_cells_of w (fun x y => (g x y o).trans (hs_partner_zero w)),
    fun x y k l => ac_disjoint w ((h x y o).mp k) ((g x y o).mp l)⟩

#print axioms hs_affine
#print axioms hs_cube
#print axioms hs_cube_zero
#print axioms hs_compact
#print axioms hs_partner
#print axioms hs_return
#print axioms hs_compact_zero
#print axioms hs_partner_zero
#print axioms hs_cells
#print axioms hs_cells_of
#print axioms hs_faces
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
