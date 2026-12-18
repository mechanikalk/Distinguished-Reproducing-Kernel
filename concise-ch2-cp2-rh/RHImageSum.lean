import RHForward
import RHLevels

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

variable {S T U : X → Prop} {W : X → X → X} {V : X → X}

/-- Sum once per image class in T. One may replace the set by a pointwise
    equivalent predicate, but a new summand must represent a fresh class. -/
def ImageSum (Q : X → X → Prop) (e o : X) (S : X → Prop) (W : X → X → X)
    (V : X → X) (z : X) (T : X → Prop) (y : X) : Prop :=
  ∀ F : (X → Prop) → X → Prop, F (fun _ => False) o →
    (∀ U x a b c, F U a → S x → SameImage Q e S x x →
      (∀ t, SameImage Q e S t x → ¬ U t) →
      am_mul Q e o (W x z) (V x) b → IntrinsicSum Q a b c →
      F (fun t => U t ∨ SameImage Q e S t x) c) →
    (∀ U U' a, F U a → (∀ t, U t ↔ U' t) → F U' a) → F T y

/-- Every finite class family has a complete row sum. No simultaneous
    choice of a representative for every class in the lattice is needed. -/
theorem image_sum_total (w : rw_marked Q e o f M D P)
    (ht : FiniteImages Q e S T) (V : X → X) (z : X)
    (scalar : ∀ x, T x → Aligned Q e (W x z)) :
    ∃ y, ImageSum Q e o S W V z T y := by
  refine ht (fun U => (∀ x, U x → Aligned Q e (W x z)) → ∃ y, ImageSum Q e o S W V z U y)
    (fun _ => ⟨o,fun _ base _ _ => base⟩) ?_ ?_ scalar
  · intro U x ih sx self fresh scal
    obtain ⟨a,prev⟩ := ih (fun t h => scal t (.inl h))
    obtain ⟨b,prod,_⟩ := am_total w (scal x (.inr self)) (V x)
    obtain ⟨c,add⟩ := (an_group w).reversible.toProbeSum.total a b
    exact ⟨c,fun F base step move =>
      step U x a b c (prev F base step move) sx self fresh prod add⟩
  intro U U' ih eq scal
  obtain ⟨a,prev⟩ := ih (fun t h => scal t ((eq t).mp h))
  exact ⟨a,fun F base step move => move U U' a (prev F base step move) eq⟩

/-- Forget the enumeration and keep the actual incoming terms. -/
theorem exact_incoming
    (sum : ImageSum Q e o S W V z (fun x => S x ∧ CoverStep Q e S x z) y) :
    Incoming Q e o (fun x u a => S x ∧ CoverStep Q e S x u ∧ a = W x u) V z y := by
  intro P start step
  let valid (T : X → Prop) := ∀ x, T x → S x ∧ CoverStep Q e S x z
  refine sum (fun T a => valid T → P a) (fun _ => start) ?_ ?_ (fun _ h => h)
  · intro U x a b c ih sx self _ prod add all
    have cover := (all x (.inr self)).2
    exact step x (W x z) b a c ⟨sx,cover,rfl⟩ prod (ih (fun t h => all t (.inl h))) add
  exact fun _ _ _ ih eq all => ih (fun t h => all t ((eq t).mp h))

theorem same_image_back (h : SameImage Q e S x y) : SameImage Q e S y x := by
  obtain ⟨A,B,C,E,p,ex,q,ey,sub,back⟩ := h
  exact ⟨C,E,A,B,q,ey,p,ex,back,sub⟩

theorem same_image_trans (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ x, S x ↔ Gaussian Q e o i x)
    (xy : SameImage Q e S x y) (yz : SameImage Q e S y z) : SameImage Q e S x z := by
  obtain ⟨A,B,C,E,p,ex,q,ey,sub,back⟩ := xy
  obtain ⟨F,G,H,J,r,ey',s,ez,sub',back'⟩ := yz
  have xz := associate_trans w hi
    ((image_associate w pin hi eq p ex q ey).mp ⟨sub,back⟩)
    ((image_associate w pin hi eq r ey' s ez).mp ⟨sub',back'⟩)
  exact ⟨A,B,H,J,p,ex,s,ez,(image_associate w pin hi eq p ex s ez).mpr xz⟩

theorem sum_move (h : ImageSum Q e o S W V z T y) (eq : ∀ t, T t ↔ U t) :
    ImageSum Q e o S W V z U y :=
  fun F base step move => move T U y (h F base step move) eq

theorem sum_append (h : ImageSum Q e o S W V z T a) (sx : S x)
    (self : SameImage Q e S x x) (fresh : ∀ t, SameImage Q e S t x → ¬ T t)
    (prod : am_mul Q e o (W x z) (V x) b) (inc : IntrinsicSum Q a b c) :
    ImageSum Q e o S W V z (fun t => T t ∨ SameImage Q e S t x) c :=
  fun F base step move => step T x a b c (h F base step move) sx self fresh prod inc

theorem sum_empty (h : ImageSum Q e o S W V z T y) (empty : ∀ x, ¬ T x) : o = y :=
  h (fun U a => (∀ x, ¬ U x) → o = a) (fun _ => rfl)
    (fun _ x _ _ _ _ _ self _ _ _ no => (no x (.inr self)).elim)
    (fun _ _ _ ih eq no => ih (fun x hx => no x ((eq x).mp hx))) empty

/-- Remove one specified class from an arbitrary enumeration. The
    coefficient may be evaluated at another name for the same image. -/
theorem sum_remove (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ t, S t ↔ Gaussian Q e o i t)
    (stable : ∀ t, S t → SameImage Q e S x t →
      SameRow Q (W x z) (W t z) ∧ SameRow Q (V x) (V t))
    (h : ImageSum Q e o S W V z T y) (mem : T x) (prod : am_mul Q e o (W x z) (V x) b) :
    ∃ a, ImageSum Q e o S W V z (fun t => T t ∧ ¬ SameImage Q e S t x) a ∧
      IntrinsicSum Q a b y := by
  let D (U : X → Prop) (t : X) := U t ∧ ¬ SameImage Q e S t x
  let Goal (U : X → Prop) (a : X) := ImageSum Q e o S W V z U a ∧
    (U x → ∃ r, ImageSum Q e o S W V z (D U) r ∧ IntrinsicSum Q r b a)
  suffices Goal T y from this.2 mem
  refine h Goal ⟨fun _ base _ _ => base,fun hx => hx.elim⟩ ?_ ?_
  · intro U t a u c ih st self fresh mul inc
    refine ⟨sum_append ih.1 st self fresh mul inc,?_⟩
    rintro (old|xt)
    · obtain ⟨r,prev,rb⟩ := ih.2 old
      obtain ⟨d,ru⟩ := (an_group w).reversible.toProbeSum.total r u
      have apart : ∀ v, SameImage Q e S v t → ¬ SameImage Q e S v x :=
        fun v vt vx => fresh x (same_image_trans w pin hi eq (same_image_back vx) vt) old
      have next := sum_append prev st self (fun v vt hv => fresh v vt hv.1) mul ru
      refine ⟨d,sum_move next ?_,an_swap w (az_rotate w (an_swap w rb) ru inc)⟩
      intro v
      constructor
      · rintro (⟨uv,no⟩|vt)
        · exact ⟨.inl uv,no⟩
        exact ⟨.inr vt,apart v vt⟩
      rintro ⟨uv|vt,no⟩
      · exact .inl ⟨uv,no⟩
      exact .inr vt
    have same := am_congr w prod mul (stable t st xt).1 (stable t st xt).2
    refine ⟨a,sum_move ih.1 ?_,(ag_rows w am_refl (am_rev same) am_refl).mp inc⟩
    intro v
    constructor
    · exact fun uv => ⟨.inl uv,fun vx => fresh v (same_image_trans w pin hi eq vx xt) uv⟩
    rintro ⟨uv|vt,no⟩
    · exact uv
    exact (no (same_image_trans w pin hi eq vt (same_image_back xt))).elim
  intro U U' a ih same
  refine ⟨sum_move ih.1 same,?_⟩
  intro hx
  obtain ⟨r,prev,inc⟩ := ih.2 ((same x).mpr hx)
  exact ⟨r,sum_move prev (fun v => ⟨fun h' => ⟨(same v).mp h'.1,h'.2⟩,
    fun h' => ⟨(same v).mpr h'.1,h'.2⟩⟩),inc⟩

theorem image_sum_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (eq : ∀ t, S t ↔ Gaussian Q e o i t)
    (stable : ∀ x t, S x → S t → SameImage Q e S x t →
      SameRow Q (W x z) (W t z) ∧ SameRow Q (V x) (V t))
    (a : ImageSum Q e o S W V z T u) (b : ImageSum Q e o S W V z T v) : SameRow Q u v := by
  refine a (fun U c => ∀ d, ImageSum Q e o S W V z U d → SameRow Q c d) ?_ ?_ ?_ v b
  · intro d other
    have od := sum_empty other (fun _ h => h)
    subst d
    exact am_refl
  · intro U x r s c ih sx self fresh prod add d other
    obtain ⟨t,prev,inc⟩ := sum_remove w pin hi eq (fun t => stable x t sx) other (.inr self) prod
    have rt : SameRow Q r t := by
      refine ih t (sum_move prev ?_)
      intro y
      constructor
      · rintro ⟨uy|yx,no⟩
        · exact uy
        exact (no yx).elim
      exact fun uy => ⟨.inl uy,fun yx => fresh y yx uy⟩
    exact (an_group w).single ((ag_rows w rt am_refl am_refl).mp add) inc
  exact fun _ _ _ ih same d other => ih d (sum_move other (fun x => (same x).symm))

#print axioms image_sum_total
#print axioms exact_incoming
#print axioms same_image_back
#print axioms same_image_trans
#print axioms sum_move
#print axioms sum_append
#print axioms sum_empty
#print axioms sum_remove
#print axioms image_sum_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
