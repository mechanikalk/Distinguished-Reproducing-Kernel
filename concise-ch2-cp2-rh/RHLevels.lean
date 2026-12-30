import RHDepth
import RHCofactor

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

/-- Two marks describe the same image of the walk. -/
def SameImage (Q : X → X → Prop) (e : X) (S : X → Prop) (y x : X) : Prop :=
  ∃ A B C E, pmv_pair Q A B ∧ A e y ∧ pmv_pair Q C E ∧ C e x ∧
    Inside (Moved S A) (Moved S C) ∧ Inside (Moved S C) (Moved S A)

/-- Enumerate a set of marks one whole image class at a time, without
    repetition. The enumeration is local to the given predicate. -/
def FiniteImages (Q : X → X → Prop) (e : X) (S T : X → Prop) : Prop :=
  ∀ F : (X → Prop) → Prop, F (fun _ => False) →
    (∀ U x, F U → S x → SameImage Q e S x x → (∀ y, SameImage Q e S y x → ¬ U y) →
      F (fun y => U y ∨ SameImage Q e S y x)) →
    (∀ U V, F U → (∀ y, U y ↔ V y) → F V) → F T

theorem same_image_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (hx : Gaussian Q e o i x) (nx : ¬ SameRow Q x o) :
    SameImage Q e S y x ↔ Associate Q e o i y x := by
  constructor
  · rintro ⟨A,B,C,E,p,ey,q,ex,sub,back⟩
    exact (image_associate w pin hi eq p ey q ex).mp ⟨sub,back⟩
  intro ass
  obtain ⟨u,hu,ux⟩ := associate_back w ass
  have gy := gaussian_mul w hi hu.1 hx ux
  obtain ⟨_,_,uy⟩ := id ass
  have ny := fun h => nx ((am_zero w uy).mpr (.inr h))
  obtain ⟨A,B,p,ey⟩ := (ra_axis w (gaussian_axis w gy)).resolve_left ny
  obtain ⟨C,E,q,ex⟩ := (ra_axis w (gaussian_axis w hx)).resolve_left nx
  exact ⟨A,B,C,E,pmv_of p,ey,pmv_of q,ex,
    (image_associate w pin hi eq (pmv_of p) ey (pmv_of q) ex).mpr ass⟩

theorem finite_incoming (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (hz : S z) (nz : ¬ SameRow Q z o) :
    FiniteImages Q e S (fun x => S x ∧ CoverStep Q e S x z) := by
  intro F empty add respect
  have parents := finite_parents w pin hi ((eq z).mp hz) nz
  refine respect _ _ (parents F empty ?_ respect) ?_
  · intro T x ft hx nx fresh
    have test := fun y => same_image_iff (y := y) w pin hi eq hx nx
    have next := add T x ft ((eq x).mpr hx) ((test x).mpr (associate_self w hi x))
      (fun y same => fresh y ((test y).mp same))
    refine respect _ _ next ?_
    intro y
    exact ⟨fun a => a.elim Or.inl (fun b => .inr ((test y).mp b)),
      fun a => a.elim Or.inl (fun b => .inr ((test y).mpr b))⟩
  intro x
  constructor
  · rintro ⟨hx,p,hp,px⟩
    have nx := fun h => nz ((am_zero w px).mpr (.inr h))
    exact ⟨(eq x).mpr hx,(cover_iff w pin hi eq hx nx).mpr ⟨p,hp,px⟩⟩
  rintro ⟨sx,edge⟩
  obtain ⟨A,B,C,E,p,ex,q,ez,cov⟩ := edge
  exact ⟨(eq x).mp sx,(image_cover w pin hi eq p ex q ez).mp cov⟩

/-- These laws mention the walk, the advance instruction, and comparison
    of paired images. They contain no arithmetic data. -/
def LevelLaws (Q : X → X → Prop) (e o : X) (S : X → Prop) (R : X → X → Prop) : Prop :=
  (∀ z, (∃ n, Depth Q e o S R z n) ↔ S z ∧ ¬ SameRow Q z o) ∧
  (∀ z m n, Depth Q e o S R z m → Depth Q e o S R z n → m = n) ∧
  (∀ x y m, Depth Q e o S R x m → SameImage Q e S y x → Depth Q e o S R y m) ∧
  (∀ x y m n, Depth Q e o S R x m → Depth Q e o S R y n → CoverStep Q e S x y → R m n) ∧
  (∀ z, S z → (¬ SameRow Q z o) → FiniteImages Q e S (fun x => S x ∧ CoverStep Q e S x z)) ∧
  ∀ T : X → Prop,
    (∀ y, S y → (¬ SameRow Q y o) → (∀ x, S x → CoverStep Q e S x y → T x) → T y) →
    ∀ z, S z → (¬ SameRow Q z o) → T z

theorem level_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H) (eq : ∀ x, S x ↔ Gaussian Q e o i x) :
    LevelLaws Q e o S (Advance M H e o) := by
  have read := fun z n => depth_iff (z := z) (n := n) w pin hi h eq
  refine ⟨?_,fun z m n a b => grade_unique w pin hi ((read z m).mp a) ((read z n).mp b),
    ?_,?_,fun _ => finite_incoming w pin hi eq,fun T step _ => cover_induction w pin hi eq T step⟩
  · intro z
    constructor
    · rintro ⟨n,depth⟩
      obtain ⟨hz,nz,_⟩ := grade_info w hi ((read z n).mp depth)
      exact ⟨(eq z).mpr hz,nz⟩
    rintro ⟨sz,nz⟩
    obtain ⟨n,g⟩ := grade_total w pin hi ((eq z).mp sz) nz
    exact ⟨n,(read z n).mpr g⟩
  · intro x y m dx same
    have g := (read x m).mp dx
    obtain ⟨hx,nx,_⟩ := grade_info w hi g
    obtain ⟨u,hu,ux⟩ := associate_back w ((same_image_iff w pin hi eq hx nx).mp same)
    exact (read y m).mpr (grade_unit w hi g hu ux)
  intro x y m n dx dy cover
  have gx := (read x m).mp dx
  have gy := (read y n).mp dy
  obtain ⟨hx,nx,hm⟩ := grade_info w hi gx
  obtain ⟨p,hp,px⟩ := (cover_iff w pin hi eq hx nx).mp cover
  obtain ⟨r,gr,inc⟩ := grade_strip w pin hi hp gy hx px
  have mr := grade_unique w pin hi gx gr
  subst r
  exact (advance_count w pin h hm).mpr inc

/-- The geometric classification and its arithmetic interpretation in
    one frame, allowing either orientation for the coordinate proof. -/
def DepthLaws (Q : X → X → Prop) (e o i : X) (S : X → Prop) (R : X → X → Prop) : Prop :=
  LevelLaws Q e o S R ∧
  (∀ z n, Depth Q e o S R z n ↔ Grade Q e o i z n) ∧
  (∀ x y z a b c, Grade Q e o i x a → Grade Q e o i y b → am_mul Q e o x y z →
    IntrinsicSum Q a b c → Grade Q e o i z c) ∧
  (∀ z n j, Turn Q e o j → Grade Q e o i z n → Grade Q e o j z n) ∧
  ∀ z, Gaussian Q e o i z → (¬ SameRow Q z o) →
    FinitePrimeClasses Q e o i (PrimeSupport Q e o i z)

theorem depth_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (h : RootMotion Q e H) :
    DepthLaws Q e o i (Walk M H o) (Advance M H e o) := by
  have eq := (number_layers w pin hi h).2.2.1
  exact ⟨level_laws w pin hi h eq,fun _ _ => depth_iff w pin hi h eq,
    fun _ _ _ _ _ _ => grade_mul w pin hi,fun _ _ _ => grade_change w hi,
    fun _ => finite_prime_support w pin hi⟩

#print axioms same_image_iff
#print axioms finite_incoming
#print axioms level_laws
#print axioms depth_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
