import FrameNativeNorm

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
open Release RayCycle

variable {X : Type} {K : X → X → X → Prop} {e f o : X}
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {r s m n l g : X}

/-- Zero in the reciprocal table reads the unit of the pairing. -/
theorem signed_zero_unit (p : Spine Q e f o) :
    Dual Q e false a b o ↔ Projective.pairing Q e a b e := by
  have op := Seed.moves p.incidence p.moves
  have zz := (p.incidence.projective_times p.moves _ _ _).mpr
    (p.times_zero_left (zero_axis p.origin))
  constructor
  · rintro ⟨c,h,d,cu,alt⟩
    have zero : Origin Q d := alt.elim (fun z => z.1)
      (fun k => ((live_factors p k p.unit).2 p.origin).elim)
    exact (pole_form p h).mp ((compact_cube_zero p cu).mp zero)
  intro h
  exact ⟨o,⟨e,h,(p.incidence.projective_plus p.moves _ _ _).mpr
    (op.plus_zero (.inl rfl) p.origin)⟩,o,⟨o,zz,zz⟩,.inl ⟨p.origin,p.origin⟩⟩

theorem signed_unit_swap (p : Spine Q e f o) (h : Projective.pairing Q e a b e) :
    Projective.pairing Q e b a e := by
  obtain ⟨_,_,rev,_⟩ := pair_value p b a
  exact adjoint_unique p (pair_hermitian p h rev) (adjoint_unit p) ▸ rev

/-- At a regular inner cell the outer pole identifies the denominator
    of the inner negative label as the adjoint compact label. -/
theorem signed_inverse_pole (p : Spine Q e f o) (ab : Abelian Q e f)
    (ra : Radial Q e a) (inv : Times Q e f d b e) :
    Dual Q e false a b o ↔ Adjoint Q e f a d := by
  have rb := (product_axes inv).2
  refine (signed_zero_unit p).trans ?_
  constructor
  · intro h
    obtain ⟨_,ad⟩ := adjoint_exists p ra
    obtain ⟨_,prod⟩ := p.product rb ad.1
    obtain rfl := pair_unique p (line_pair p rb ad prod) (signed_unit_swap p h)
    have nb := (live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr inv) p.unit).2
    exact p.cancel_right nb (ab prod) inv ▸ ad
  exact fun adj => signed_unit_swap p (line_pair p rb adj (ab inv))

/-- No numerical representation is assumed. The compact and negative
    labels of a single pair are used as a second ordered input. -/
theorem signed_nested_pole (law : ReturnsAt K e f o)
    (pos : K x y a) (neg : Dual (Links K) e false x y b)
    (xy : Projective.pairing (Links K) e x y v)
    (yx : Projective.pairing (Links K) e y x w) :
    Dual (Links K) e false a b o ↔ Plus (Links K) e f v w o := by
  obtain ⟨p,anc,ab,ag⟩ := geometry law
  have mul := p.incidence.projective_times p.moves
  have plus := p.incidence.projective_plus p.moves
  have vw := pair_hermitian p xy yx
  obtain ⟨c,h,d,cu,alt⟩ := neg
  rcases alt with z|inv
  · have ev := (pole_form p h).mp ((compact_cube_zero p cu).mp z.1)
    obtain rfl := pair_unique p xy ev
    obtain rfl := pair_unique p yx (signed_unit_swap p ev)
    constructor
    · intro y
      have ba := signed_unit_swap p ((signed_zero_unit p).mp y)
      obtain rfl := p.pin z.2
      exact (p.unit ((pair_unique p ba (pair_zero_left p a)).symm ▸ p.origin)).elim
    exact fun s => (p.unit (p.double_zero ⟨_,p.origin,s⟩)).elim
  obtain ⟨g,⟨_,k,l⟩,ax⟩ := (ag _ _ _).mp pos
  obtain ⟨_,q,t⟩ := h
  obtain rfl := pair_unique p k xy
  obtain rfl := pair_unique p q xy
  have ra : Radial (Links K) e a := by
    obtain ⟨_,_,last⟩ := ax
    exact product_axis ((mul _ _ _).mp last)
  exact (signed_inverse_pole p ab ra ((mul _ _ _).mp inv)).trans
    (signed_cubes_adjoint p anc ab vw ((plus _ _ _).mp l) ((plus _ _ _).mp t) ax cu)

#print axioms signed_zero_unit
#print axioms signed_unit_swap
#print axioms signed_inverse_pole
#print axioms signed_nested_pole
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.SignedFrame
