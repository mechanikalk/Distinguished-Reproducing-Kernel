import OrbitLogic

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- At any given reciprocal radius a located cut supplies an alternative.
   Either the inverse lies in the ball or there is a bound on x itself. -/
theorem inverse_cut (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f j)
    (loc : ∀ a, SquareValue Q e f a → Located Q e a)
    (rx : Radial Q e x) (ry : Radial Q e y) (xy : Times Q e f x y e)
    (pa : Positive Q e a) : Bound Q e f y a ∨ Continuity.Finite Q e f x := by
  have c : Abelian Q e f := fun {_ _ _} => m.panel.drawing_comm
  have ne : NormGraph Q e f e e :=
    ⟨_,adjoint_conjugate p anc (adjoint_unit p),p.unit_left (.inl rfl)⟩
  obtain ⟨_,nx⟩ := Basis.norm_axis m.panel rx
  obtain ⟨_,ny⟩ := Basis.norm_axis m.panel ry
  have inv := Basis.norm_product m.panel nx ny ne xy
  obtain ⟨_,ph,h2⟩ := pos_half m pa
  rcases loc _ (norm_represented p anc ⟨_,ny⟩) _ _ _ ph ph
      ((m.panel.plus_iff _ _ _).mpr h2) with high|low
  · obtain ⟨_,pq,hq⟩ := pos_div m ph (pos_unit m)
    have le := norm_reverse_inverse p c (norm_represented p anc (pos_rep m pq))
      (norm_represented p anc ⟨_,nx⟩) (c hq) inv ((norm_test p anc _ _).mp high.1)
    exact .inr ⟨_,pq,bound_of_norm_le p anc nx le⟩
  exact .inl (bound_of_norm_le p anc ny ((norm_test p anc _ _).mp low.1))

/- The constant-domain distributivity step needed below has a fixed
   right-hand disjunct. Binary countable choice and LPO suffice for it. -/
theorem binary_distribute
    (choose : ∀ R : Nat → Bool → Prop, (∀ n, ∃ b, R n b) → ∃ u : Nat → Bool, ∀ n, R n (u n))
    (lpo : ∀ u : Nat → Bool, (∀ n, u n = false) ∨ ∃ n, u n = true)
    (A : Nat → Prop) (C : Prop) (each : ∀ n, A n ∨ C) :
    (∀ n, A n) ∨ C := by
  let R := fun n b => (b=false → A n) ∧ (b=true → C)
  obtain ⟨u,hu⟩ := choose R (by
    intro n
    rcases each n with h|h
    · exact ⟨false,(fun _ => h),fun bad => Bool.noConfusion bad⟩
    exact ⟨true,(fun bad => Bool.noConfusion bad),fun _ => h⟩)
  rcases lpo u with all|⟨n,yes⟩
  · exact .inl (fun n => (hu n).1 (all n))
  exact .inr ((hu n).2 yes)

/- This direction needs separation, located norms and distribution over
   the marks. It uses no classification or completeness of an ambient field. -/
theorem distributed_bounds (h : Basis.Basic Q e f i)
    (p : Spine Q e f o) (anc : Anchor Q e) (m : Mobile Q e f j)
    (loc : ∀ a, SquareValue Q e f a → Located Q e a) (sep : Continuity.Separated Q e f)
    (dist : ∀ (A : Nat → Prop) (C : Prop), (∀ n, A n ∨ C) → (∀ n, A n) ∨ C) :
    ∀ x, Radial Q e x → Continuity.Finite Q e f x := by
  intro x rx
  rcases p.split rx with zero|live
  · exact ⟨_,pos_unit m,bound_zero m zero (pos_unit m)⟩
  obtain ⟨y,ry,ny,xy,_,_⟩ := p.two_sided_inverse rx live
  let A := fun n => ∀ k a, Numeral Q e f n k → Radius Q e k a → Bound Q e f y a
  have each (n : Nat) : A n ∨ Continuity.Finite Q e f x := by
    obtain ⟨k,nk⟩ := h.number n
    have mk := (Basis.mark_iff_numeral h k).mpr ⟨n,nk⟩
    obtain ⟨a,ra,pa⟩ := radius_exists m mk
    rcases inverse_cut p anc m loc rx ry xy pa with small|finite
    · left
      intro k' a' nk' ra'
      obtain rfl := (Axis.numeral_iff h.frame nk nk').mpr rfl
      exact radius_unique m mk ra ra' ▸ small
    exact .inr finite
  apply (dist A _ each).resolve_left
  intro all
  apply ny
  apply sep
  intro t pt
  obtain ⟨k,a,mk,ra,inside⟩ := radius_cofinal m pt
  obtain ⟨n,nk⟩ := (Basis.mark_iff_numeral h k).mp mk
  exact (still_ball m p.origin pt).mp
    (inside ((still_ball m p.origin (radius_positive m mk ra)).mpr (all n k a nk ra)))

#print axioms inverse_cut
#print axioms binary_distribute
#print axioms distributed_bounds

theorem symmetry_distributed (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o)
    (dist : ∀ (A : Nat → Prop) (C : Prop), (∀ n, A n ∨ C) → (∀ n, A n) ∨ C) :
    let P := Links (Entries F)
    ∀ x, SquareValue P e f x → ∃ t, Positive P e t ∧ NormBelow P e f x t := by
  have d := r.source.diagonal.tests
  have ft := flag_tests d
  have m := twin_mobile ft (flag_twin d)
  have axis := (SymmetryTest.axis_iff F r).mp s
  have sep := (unit_alone_iff d).mp ((germ_iff r).mp (axis_roots F r axis).2)
  have cov := row_cover F r s
  obtain ⟨i,gi⟩ := cover_generator m cov
  have turn := (generator_iff m).mp gi
  have b : Basis.Basic (FlagPlane (Links (Entries F)) e f) (east r.spine) (north r.spine) i :=
    ⟨turn.panel,Polar.no_return (flag_spine r.spine) ft.1.geometry.anchor,turn.turn⟩
  exact (flag_bound_iff d).mpr (distributed_bounds b (flag_spine r.spine)
    ft.1.geometry.anchor m (norm_recover ft (flag_twin d) cov).2.1.1 sep dist)

/- The choice hypothesis is explicit and used only going from LPO to
   bounds. The other direction holds in the underlying Lean logic. -/
theorem bounds_iff_lpo (F : X → X → X) (s : SymmetryTest.Test F e f o)
    (choose : ∀ R : Nat → Bool → Prop, (∀ n, ∃ b, R n b) → ∃ u : Nat → Bool, ∀ n, R n (u n)) :
    let P := Links (Entries F)
    (∀ x, SquareValue P e f x → ∃ t, Positive P e t ∧ NormBelow P e f x t) ↔
      ∀ u : Nat → Bool, (∀ n, u n = false) ∨ ∃ n, u n = true :=
  ⟨fun bound => symmetry_lpo F s (fun x _ => bound x),
   fun lpo => symmetry_distributed F ((ReflectionTest.local_iff F).mp s.1) s.2.2
     (binary_distribute choose lpo)⟩

#print axioms symmetry_distributed
#print axioms bounds_iff_lpo

/- Geometric characterization without any choice premise. It is enough
   to test common radial points. In the converse the origin already
   witnesses an overlap whenever the reciprocal is inside its ball. -/
theorem bounds_iff_disjoint (F : X → X → X) (r : ReturnsAt (Entries F) e f o)
    (s : PreservesRows F e o) :
    let P := Links (Entries F)
    (∀ x, SquareValue P e f x → ∃ t, Positive P e t ∧ NormBelow P e f x t) ↔
    ∀ x y, Radial P e x → Radial P e y → x ≠ y →
      ∃ a, Positive P e a ∧ ∀ u, Radial P e u → Ball P e u x a → Ball P e u y a → False := by
  intro P
  have d := r.source.diagonal.tests
  have p := d.1.geometry.spine
  have ft := flag_tests d
  have fp := flag_spine p
  have m := twin_mobile ft (flag_twin d)
  have lft := flag_lift p
  have rad := lft.radial_iff (k:=east p) (.inl rfl)
  have pos := lift_positive_iff lft p (ae:=east p) rfl
  have ball := lift_ball_iff lft p (ae:=east p) rfl
  apply (flag_bound_iff d).trans
  constructor
  · intro bound x y rx ry ne
    obtain ⟨v,rfl⟩ := lft.onto x
    obtain ⟨w,rfl⟩ := lft.onto y
    obtain ⟨a,pa,g⟩ := inverse_gap fp ft.1.geometry.anchor m bound
      ((rad v).mpr rx) ((rad w).mpr ry) (fun eq => ne (congrArg Flag.point eq))
    refine ⟨_,(pos a).mp pa,?_⟩
    intro u ru ux uy
    obtain ⟨z,rfl⟩ := lft.onto u
    exact g z ((ball z v a ru).mpr ux) ((ball z w a ru).mpr uy)
  intro disjoint x rx
  rcases fp.split rx with zero|live
  · exact ⟨_,pos_unit m,bound_zero m zero (pos_unit m)⟩
  obtain ⟨y,ry,ny,xy,_,_⟩ := fp.two_sided_inverse rx live
  have ne : o ≠ y.point := fun eq => ny ((lft.origin y).mpr (eq ▸ p.origin))
  obtain ⟨t,pt,no⟩ := disjoint o y.point (zero_axis p.origin) ((rad y).mp ry) ne
  obtain ⟨a,rfl⟩ := lft.onto t
  have pa := (pos a).mpr pt
  have cov := row_cover F r s
  have loc := (norm_recover ft (flag_twin d) cov).2.1.1
  exact (inverse_cut fp ft.1.geometry.anchor m loc rx ry xy pa).resolve_left
    (fun small => no o (zero_axis p.origin) (.inl rfl)
      ((ball (center p) y a (zero_axis p.origin)).mp ((still_ball m fp.origin pa).mpr small)))

#print axioms bounds_iff_disjoint
end OrbitTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
