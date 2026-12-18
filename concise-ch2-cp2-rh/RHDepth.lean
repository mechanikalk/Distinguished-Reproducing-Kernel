import RHGrade
import RHCovers
import RHNumbers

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

variable {S : X → Prop} {H : X → X → Prop}

/-- The motion carries the walk onto itself. -/
def FullMark (Q : X → X → Prop) (e : X) (S : X → Prop) (u : X) : Prop :=
  ∃ A B, pmv_pair Q A B ∧ A e u ∧ Inside (Moved S A) S ∧ Inside S (Moved S A)

/-- The next smaller paired image, read at the two marks. -/
def CoverStep (Q : X → X → Prop) (e : X) (S : X → Prop) (a b : X) : Prop :=
  ∃ A B C E, pmv_pair Q A B ∧ A e a ∧ pmv_pair Q C E ∧ C e b ∧
    CoverImage Q S (Moved S A) (Moved S C)

/-- Start at a full image. Each time the image passes to an immediate
    subimage, advance the point used to keep track of the depth. -/
def Depth (Q : X → X → Prop) (e o : X) (S : X → Prop) (R : X → X → Prop) (z n : X) : Prop :=
  ∀ T : X → X → Prop, (∀ u, FullMark Q e S u → T u o) →
    (∀ x m y r, T x m → CoverStep Q e S x y → R m r → T y r) → T z n

theorem full_mark_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x) :
    FullMark Q e S u ↔ LatticeUnit Q e o i u := by
  constructor
  · rintro ⟨A,B,ab,eu,sub,back⟩
    exact (image_full w pin hi eq ab eu).mp ⟨sub,back⟩
  intro hu
  obtain ⟨_,nu,_⟩ := grade_info w hi (grade_base hu)
  obtain ⟨A,B,p,eu⟩ := (ra_axis w (gaussian_axis w hu.1)).resolve_left nu
  exact ⟨A,B,pmv_of p,eu,(image_full w pin hi eq (pmv_of p) eu).mpr hu⟩

theorem cover_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o) :
    CoverStep Q e S x y ↔ ∃ p, PrimeEquation Q e o i p ∧ am_mul Q e o p x y := by
  constructor
  · rintro ⟨A,B,C,E,p,ex,q,ey,edge⟩
    exact (image_cover w pin hi eq p ex q ey).mp edge
  rintro ⟨p,hp,px⟩
  have ny := fun h => ((am_zero w px).mp h).elim hp.2.1 nx
  obtain ⟨A,B,pair,ex⟩ := (ra_axis w (gaussian_axis w hx)).resolve_left nx
  obtain ⟨C,E,other,ey⟩ := (ra_axis w (gaussian_axis w (gaussian_mul w hi hp.1 hx px))).resolve_left ny
  exact ⟨A,B,C,E,pmv_of pair,ex,pmv_of other,ey,
    (image_cover w pin hi eq (pmv_of pair) ex (pmv_of other) ey).mpr ⟨p,hp,px⟩⟩

/-- At a counted point the relational advance is exactly the successor. -/
theorem advance_count (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) (hm : rc_count Q e o m) :
    Advance M H e o m n ↔ IntrinsicSum Q m e n := by
  obtain ⟨total,step⟩ := advance_step w pin h
  refine ⟨step,?_⟩
  intro inc
  obtain ⟨r,mr⟩ := total m
  have rn : r = n := pin (rw_exact pin (am_star_axis w (rc_self w (rc_succ hm inc))))
    ((an_group w).single (step mr) inc)
  exact rn ▸ mr

/-- A count obtained from the walk and contact inclusions agrees with
    total prime multiplicity for either choice of orientation. -/
theorem depth_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H)
    (eq : ∀ x, S x ↔ Gaussian Q e o i x) :
    Depth Q e o S (Advance M H e o) z n ↔ Grade Q e o i z n := by
  constructor
  · intro path
    refine path (Grade Q e o i)
      (fun _ full => grade_base ((full_mark_iff w pin hi eq).mp full)) ?_
    intro x m y r ih cover next
    obtain ⟨hx,nx,hm⟩ := grade_info w hi ih
    obtain ⟨p,hp,px⟩ := (cover_iff w pin hi eq hx nx).mp cover
    exact grade_step hp ih px ((advance_count w pin h hm).mp next)
  intro g T start step
  suffices Grade Q e o i z n ∧ T z n from this.2
  refine g (fun a b => Grade Q e o i a b ∧ T a b)
    (fun u hu => ⟨grade_base hu,start u ((full_mark_iff w pin hi eq).mpr hu)⟩) ?_
  intro p x m y r hp ih px inc
  obtain ⟨hx,nx,hm⟩ := grade_info w hi ih.1
  exact ⟨grade_step hp ih.1 px inc,step x m y r ih.2
    ((cover_iff w pin hi eq hx nx).mpr ⟨p,hp,px⟩) ((advance_count w pin h hm).mpr inc)⟩

/-- Every possible incoming cover has smaller grade, with no preferred
    factorization and no global choice of grades. -/
theorem cover_induction (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (T : X → Prop)
    (step : ∀ y, S y → (¬ SameRow Q y o) → (∀ x, S x → CoverStep Q e S x y → T x) → T y)
    (hz : S z) (nz : ¬ SameRow Q z o) : T z := by
  let Goal (m : X) := ∀ y, Grade Q e o i y m → T y
  obtain ⟨n,g⟩ := grade_total w pin hi ((eq z).mp hz) nz
  refine count_descent w pin Goal ?_ (grade_info w hi g).2.2 z g
  intro r _ ih y gy
  obtain ⟨hy,ny,_⟩ := grade_info w hi gy
  refine step y ((eq y).mpr hy) ny ?_
  intro x sx edge
  obtain ⟨A,B,C,E,pair,ex,other,ey,cov⟩ := edge
  obtain ⟨p,hp,px⟩ := (image_cover w pin hi eq pair ex other ey).mp cov
  obtain ⟨m,gx,inc⟩ := grade_strip w pin hi hp gy ((eq x).mp sx) px
  exact ih m (grade_info w hi gx).2.2 ⟨e,count_one w,am_one_live w,inc⟩ x gx

#print axioms full_mark_iff
#print axioms cover_iff
#print axioms advance_count
#print axioms depth_iff
#print axioms cover_induction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
