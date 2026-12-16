import OrderedSplitLaws

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {A B C D I T U V W Z : polar_code_carrier Q e}

/-- Even the prescribed value of the inverse at zero is fixed. -/
theorem ordered_split_fixed_inverse (p : Spine Q e f o) (ab : Abelian Q e f)
    (fixed : eqc (polar_code_star p A) A) :
    eqc (polar_code_star p (polar_code_inv p A)) (polar_code_inv p A) := by
  obtain ⟨_,ra,aa,_⟩ := A.property
  rcases p.split ra with h|nz
  · have inv := (polar_code_inv_sharp p aa).mpr (.inl ⟨h,p.origin⟩)
    exact (ordered_split_fixed_read p inv).mpr (adjoint_zero p)
  obtain ⟨_,rb,bb,_⟩ := (polar_code_inv p A).property
  have inv := (polar_code_inv_read p aa (fun eq => nz (eq.symm ▸ p.origin))).mp bb
  have fa := (ordered_split_fixed_read p aa).mp fixed
  obtain ⟨_,adj⟩ := adjoint_exists p rb
  have eq := p.cancel_right nz (fa.inverse p adj (ab inv)) inv
  exact (ordered_split_fixed_read p bb).mpr (eq ▸ adj)

/-- The fixed part is closed under the recovered field operations.
    The last two products give the genuine inverse rule off zero. -/
theorem ordered_split_fixed (r : ReturnsAt K e f o) :
    let p := r.spine
    let fixed := fun a => eqc (polar_code_star p a) a
    let zero := polar_code_zero p
    let one := polar_code_one (Links K) e
    let mul := polar_code_mul p
    let inv := polar_code_inv p
    fixed zero ∧ fixed one ∧
      ∀ a b : Rc, fixed a → fixed b →
        fixed (polar_code_add p a b) ∧ fixed (mul a b) ∧ fixed (polar_code_neg p a) ∧
        fixed (inv a) ∧ (¬ eqc a zero → eqc (mul a (inv a)) one ∧ eqc (mul (inv a) a) one) := by
  intro p fixed zero one mul inv
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,comm,_,_,inverse,sa,sm,_⟩ := polar_code_laws r
  refine ⟨(ordered_split_fixed_read p (polar_code_zero_read p)).mpr (adjoint_zero p),
    (ordered_split_fixed_read p (polar_code_one_read _ _)).mpr (adjoint_unit p),?_⟩
  intro a b fa fb
  exact ⟨R.trans (sa a b) (polar_code_sum p fa fb),R.trans (sm a b) (polar_code_prod p fa fb),
    R.trans (polar_code_star_neg r a) (polar_code_opposite p fa),
    ordered_split_fixed_inverse p (geometry r).2.2.1 fa,
    fun nz => ⟨inverse a nz,R.trans (comm _ _) (inverse a nz)⟩⟩

/-- Transport the geometric norm-root condition to the scalar codes
    before choosing any phase. -/
theorem ordered_split_norm_roots (p : Spine Q e f o) :
    FixedRoots Q e f ↔
      ∀ a : Sc, ∃ c, eqc (polar_code_star p c) c ∧
        eqc (polar_code_mul p c c) (polar_code_mul p a (polar_code_star p a)) := by
  constructor
  · intro roots A
    obtain ⟨_,_,aa,_⟩ := A.property
    obtain ⟨_,_,jj,_⟩ := (polar_code_star p A).property
    obtain ⟨_,_,nn,_⟩ := (polar_code_mul p A (polar_code_star p A)).property
    obtain ⟨c,fc,cc⟩ := roots _ ⟨_,_,(polar_code_star_read p aa).mp jj,
      (polar_code_mul_read p aa jj).mp nn⟩
    have here : (polar_code_of c fc.radial).val c := rfl
    exact ⟨_,(ordered_split_fixed_read p here).mpr fc,
      _,(polar_code_mul_read p here here).mpr cc,nn⟩
  rintro roots w ⟨x,_,adj,prod⟩
  have here : (polar_code_of x adj.radial).val x := rfl
  have wn := (polar_code_mul_read p here ((polar_code_star_read p here).mpr adj)).mpr prod
  obtain ⟨C,fc,norm⟩ := roots (polar_code_of x adj.radial)
  obtain ⟨_,_,cc,_⟩ := C.property
  exact ⟨_,(ordered_split_fixed_read p cc).mp fc,
    (polar_code_mul_read p cc cc).mp ((polar_code_ext.mp norm w).mpr wn)⟩

variable {J : polar_code_carrier (Links K) e}

/-- With a phase, fixed roots of represented norms are equivalent to
    square roots of sums of two squares inside the fixed part. -/
theorem ordered_split_roots (r : ReturnsAt K e f o) (ph : ordered_phase r.spine J) :
    let p := r.spine
    let add := polar_code_add p
    let mul := polar_code_mul p
    let star := polar_code_star p
    FixedRoots (Links K) e f ↔
      ∀ a b : Rc, eqc (star a) a → eqc (star b) b →
        ∃ c, eqc (star c) c ∧ eqc (mul c c) (add (mul a a) (mul b b)) := by
  intro p add mul star
  have R := polar_code_equivalence (Links K) e
  have ab : Abelian (Links K) e f := (geometry r).2.2.1
  refine (ordered_split_norm_roots p).trans ?_
  constructor
  · intro roots a b fa fb
    let t := add a (mul J b)
    have pair : ordered_split_pair p J t a b := ⟨fa,fb,R.refl _⟩
    obtain ⟨c,fc,sq⟩ := roots t
    exact ⟨c,fc,R.trans sq (ordered_split_norm p ab ph pair).1⟩
  intro roots t
  have pair := (ordered_split_unique r ph t).1
  obtain ⟨c,fc,sq⟩ := roots _ _ pair.1 pair.2.1
  exact ⟨c,fc,R.trans sq (R.symm (ordered_split_norm p ab ph pair).1)⟩

#print axioms ordered_split_fixed_inverse
#print axioms ordered_split_fixed
#print axioms ordered_split_norm_roots
#print axioms ordered_split_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
