import RHEarlyIntrinsic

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

/-- Solvability and cancellation of directional readings for the
    intrinsic operation, before the four-direction condition. -/
theorem early_intrinsic_reversible (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    Seed.Reversible Q (IntrinsicSum Q) := by
  have eq := early_intrinsic sym loop zero rot fe run cover both slide oe
  have r := early_reversible sym loop zero rot fe run cover both slide oe
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro x y
    obtain ⟨z,h⟩ := r.toProbeSum.total x y
    exact ⟨z,(eq _ _ _).mpr h⟩
  · intro a za x
    exact ⟨(eq _ _ _).mpr (r.toProbeSum.zero za x).1,(eq _ _ _).mpr (r.toProbeSum.zero za x).2⟩
  · intro k x u y v z w nk xu yv xy uv
    exact r.toProbeSum.compatible nk xu yv ((eq _ _ _).mp xy) ((eq _ _ _).mp uv)
  · intro x z
    obtain ⟨y,h⟩ := r.onto x z
    exact ⟨y,(eq _ _ _).mpr h⟩
  intro k x y z u v nk xy xu
  exact r.back nk ((eq _ _ _).mp xy) ((eq _ _ _).mp xu)

/-- The two bracketings follow the same two translations from y,
    first by x and then by z or in the opposite order. -/
theorem early_sum_assoc (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e)
    (xy : CrossSum Q e f o x y a) (yz : CrossSum Q e f o y z b)
    (az : CrossSum Q e f o a z u) (xb : CrossSum Q e f o x b v) : SameRow Q u v := by
  obtain ⟨A,B,p,q,ox,ya⟩ := xy
  obtain ⟨M,N,m,n,oz⟩ := early_cross_total sym loop zero rot fe run cover both slide oe z
  obtain ⟨i,ai⟩ := (chain_parallel m.toParallel n.toParallel).total a
  obtain ⟨j,yj⟩ := (chain_parallel m.toParallel n.toParallel).total y
  have pr := chain_parallel p.toParallel q.toParallel
  obtain ⟨r,jr⟩ := pr.total j
  obtain ⟨s,bs⟩ := pr.total b
  have ui := early_sum_comm sym loop zero rot fe run cover both slide oe az ⟨M,N,m,n,oz,ai⟩
  have bj := early_sum_comm sym loop zero rot fe run cover both slide oe yz ⟨M,N,m,n,oz,yj⟩
  have ir := early_cross_comm sym loop zero rot fe run cover both slide oe p q m n ya ai yj jr
  have sr := pmx_row sym (pmx_of pr) bs jr bj
  have sv := early_sum_single sym loop zero rot fe run cover both slide oe ⟨A,B,p,q,ox,bs⟩ xb
  exact am_trans ui (am_trans ir (am_trans (am_rev sr) sv))

/-- The intrinsic operation is an abelian group on rows. Its
    construction does not use any test on diagonal values. -/
theorem early_abelian (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (zero : Origin Q o)
    (rot : hs_perp_motion Q R) (fe : R f e) (run : Contact.Reproduce Q e)
    (cover : ∀ x, (∃ t, Radial Q f t ∧ Q x t) ∨ Aligned Q e x)
    (both : ∀ x y, Contact.Agree Q e x y → Contact.Agree Q f x y → Contact.Row Q x y)
    (slide : Slide Q f T) (oe : T o e) :
    Seed.Reversible Q (IntrinsicSum Q) ∧
    (∀ {x y z w}, IntrinsicSum Q x y z → IntrinsicSum Q x y w → SameRow Q z w) ∧
    (∀ {x y z a b u v}, IntrinsicSum Q x y a → IntrinsicSum Q y z b →
      IntrinsicSum Q a z u → IntrinsicSum Q x b v → SameRow Q u v) ∧
    (∀ {x y u v}, IntrinsicSum Q x y u → IntrinsicSum Q y x v → SameRow Q u v) ∧
    (∀ {x y z u v}, IntrinsicSum Q x y u → IntrinsicSum Q x z v →
      SameRow Q u v → SameRow Q y z) ∧
    ∀ x, ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
  have eq := early_intrinsic sym loop zero rot fe run cover both slide oe
  have rev := early_intrinsic_reversible sym loop zero rot fe run cover both slide oe
  have comm {x y u v} (h : IntrinsicSum Q x y u) (g : IntrinsicSum Q y x v) :=
    early_sum_comm sym loop zero rot fe run cover both slide oe ((eq _ _ _).mp h) ((eq _ _ _).mp g)
  refine ⟨rev,fun h g => early_sum_single sym loop zero rot fe run cover both slide oe
    ((eq _ _ _).mp h) ((eq _ _ _).mp g),?_,fun h g => comm h g,?_,?_⟩
  · intro x y z a b u v xy yz az xb
    exact early_sum_assoc sym loop zero rot fe run cover both slide oe ((eq _ _ _).mp xy) ((eq _ _ _).mp yz)
      ((eq _ _ _).mp az) ((eq _ _ _).mp xb)
  · intro x y z u v h g uv k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk h g (fun t _ => uv t) k (.inl rfl)
    exact ⟨fun h => (back (fun z => z y (sym _ _ h))).mp h,
      fun h => (back (fun q => q z (sym _ _ h))).mpr h⟩
  intro x
  obtain ⟨y,xy⟩ := rev.onto x o
  obtain ⟨z,yx⟩ := rev.toProbeSum.total y x
  have oz := comm xy yx
  exact ⟨y,xy,(ir_carry_sum (dc_rows sym) am_refl am_refl oz).mpr yx⟩

#print axioms early_intrinsic_reversible
#print axioms early_sum_assoc
#print axioms early_abelian
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
