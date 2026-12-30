import RHCorePath
import RHCellPaths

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

variable {A B C : (X × X) × X × X}
variable {S : X → Prop} {K L : X → X → X → Prop} {g h : X}

/-- Use only the ratios of the two tables and the endpoint image. -/
def CoreReading (Q : X → X → Prop) (e o : X) (S : X → Prop)
    (K L : X → X → X → Prop) (t x u : X) : Prop :=
  ∃ y A, SameImage Q e S y x ∧
    CellPath Q e o S K L (CoreUpdate Q e o t) ((e,o),o,e) y A ∧ CoreValue Q A u

theorem core_reading_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o) :
    CoreReading Q e o S K L t x u ↔ ∃ A, CorePath Q e o i t x A ∧ CoreValue Q A u := by
  constructor
  · rintro ⟨y,A,yx,cells,value⟩
    exact ⟨A,norm_path_unit w hi (cell_path_norm w pin hi eq k' l' cells)
      ((same_image_iff w pin hi eq hx nx).mp yx),value⟩
  rintro ⟨A,path,value⟩
  obtain ⟨y,yx,cells⟩ := norm_path_cells w pin hi eq k' l' path
  exact ⟨y,A,yx,cells,value⟩

/-- A unique value over the entire image, including repeated factors. -/
theorem core_reading (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rt : Aligned Q e t) (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o) :
    ∃ u, ∀ y, SameImage Q e S y x → ∀ v, CoreReading Q e o S K L t y v ↔ v=u := by
  obtain ⟨A,path⟩ := core_path_total w pin hi rt hx nx
  obtain ⟨u,value⟩ := core_value_total w A
  refine ⟨u,?_⟩
  intro y yx v
  have xy := associate_back w ((same_image_iff w pin hi eq hx nx).mp yx)
  have other := norm_path_unit w hi path xy
  obtain ⟨hy,ny,_⟩ := norm_path_info w hi other
  apply (core_reading_iff w pin hi eq k' l' hy ny).trans
  constructor
  · rintro ⟨B,right,last⟩
    have same := core_path_unique w pin hi rt path right xy
    subst B
    exact core_value_unique w pin (core_path_axes w rt path) last value
  intro vu
  subst v
  exact ⟨A,other,value⟩

/-- P = N + tH on every path. On nonempty paths the stored previous
    power also satisfies tV = W, with no test for invertibility of t. -/
theorem core_components (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rt : Aligned Q e t) (path : CorePath Q e o i t x A) :
    Gaussian Q e o i x ∧ (∃ m y, NormAt Q e o x m ∧ am_mul Q e o t A.1.2 y ∧
      IntrinsicSum Q m y A.1.1) ∧ (¬ LatticeUnit Q e o i x → am_mul Q e o t A.2.1 A.2.2) := by
  refine path (fun x A => Gaussian Q e o i x ∧ (∃ m y, NormAt Q e o x m ∧
    am_mul Q e o t A.1.2 y ∧ IntrinsicSum Q m y A.1.1) ∧
    (¬ LatticeUnit Q e o i x → am_mul Q e o t A.2.1 A.2.2)) ?_ ?_
  · intro x hu
    exact ⟨hu.1,⟨e,o,unit_norm w hi hu,am_zero_right w rt,
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) e).2⟩,fun h => (h hu).elim⟩
  rintro p x b n A B hp ⟨hx,⟨m,y,xm,th,hy⟩,_⟩ px pn step
  have hb := gaussian_mul w hi hp.1 hx px
  obtain ⟨k,bk,_⟩ := gaussian_norm w hi hb
  obtain ⟨v,tv,hv⟩ := channel_invariant w rt (norm_aligned w pn) step.1 th hy (norm_mul w pn xm px bk)
  have power : am_mul Q e o t B.2.1 B.2.2 := step.2.1.symm ▸ step.2.2
  exact ⟨hb,⟨k,v,bk,tv,hv⟩,fun _ => power⟩

theorem core_channels (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (rt : Aligned Q e t) (tz : IntrinsicSum Q z e t)
    (path : CorePath Q e o i t x A) (value : CoreValue Q A u) (non : ¬ LatticeUnit Q e o i x) :
    ∃ m r s, NormAt Q e o x m ∧ am_mul Q e o t u r ∧ am_mul Q e o z A.1.1 s ∧
      ∃ a, IntrinsicSum Q s A.2.2 a ∧ IntrinsicSum Q a m r := by
  obtain ⟨_,⟨m,y,xm,th,hp⟩,pow⟩ := core_components w hi rt path
  obtain ⟨r,s,tu,zp,out⟩ := core_identity w tz th hp value (pow non)
  exact ⟨m,r,s,xm,tu,zp,out⟩

theorem core_prime (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (rt : Aligned Q e t) (hp : PrimeEquation Q e o i p)
    (pn : NormAt Q e o p n) (path : CorePath Q e o i t p A) (value : CoreValue Q A u) :
    IntrinsicSum Q t n u := by
  have rn := norm_aligned w pn
  obtain ⟨B,step⟩ := core_update_total w rt rn ((e,o),o,e)
  have other : CorePath Q e o i t p B := norm_path_step hp (norm_path_base (unit_one w hi))
    (am_one_right w (gaussian_axis w hp.1)) pn step
  have same := core_path_unique w pin hi rt path other (associate_self w hi p)
  subst A
  have ve : B.2.1 = e := step.2.1
  have first : ∃ a, IntrinsicSum Q B.1.1 e a ∧ IntrinsicSum Q u B.1.2 a := ve ▸ value
  have up := core_base w pin rt rn step.1 first
  obtain ⟨_,_,tn,cp,_⟩ := step.1
  subst u
  exact (ag_rows w am_refl am_refl (am_congr w (am_one_right w (ad_axis w cp)) cp
    am_refl am_refl)).mp tn

/-- Peel any prime divisor. Both endpoint states may have been obtained
    in unrelated orders. The recurrence holds for that very divisor. -/
theorem core_divisor (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (rt : Aligned Q e t) (hp : PrimeEquation Q e o i p)
    (pn : NormAt Q e o p n) (px : am_mul Q e o p x b) (non : ¬ LatticeUnit Q e o i x)
    (left : CorePath Q e o i t x A) (first : CoreValue Q A u)
    (right : CorePath Q e o i t b B) (last : CoreValue Q B r) :
    ∃ m d, NormAt Q e o x m ∧ am_mul Q e o n A.2.1 d ∧
      ∃ a b', IntrinsicSum Q t n a ∧ am_mul Q e o a u b' ∧
        ∃ c, IntrinsicSum Q r d c ∧ IntrinsicSum Q c m b' := by
  have rn := norm_aligned w pn
  obtain ⟨C,step⟩ := core_update_total w rt rn A
  have same := core_path_unique w pin hi rt right (norm_path_step hp left px pn step)
    (associate_self w hi b)
  subst B
  obtain ⟨_,⟨m,y,xm,th,hy⟩,pow⟩ := core_components w hi rt left
  obtain ⟨d,nv,_⟩ := am_total w rn A.2.1
  obtain ⟨a,pv,rh⟩ := last
  have pl : IntrinsicSum Q C.1.1 A.2.2 a := step.2.1 ▸ pv
  exact ⟨m,d,xm,nv,core_step w rt rn step.1 th hy first ⟨a,pl,rh⟩ (pow non) nv⟩

#print axioms core_reading_iff
#print axioms core_reading
#print axioms core_components
#print axioms core_channels
#print axioms core_prime
#print axioms core_divisor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
