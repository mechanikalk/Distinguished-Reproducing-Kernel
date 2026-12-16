import ContactCollision
import ScriptSignQuadraticShift
import OrderedHeatPoint
import OrderedCycle

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open Release RayCycle RowsTurn Temperature Ordered ScriptSign
open NativeIncidencePlane (Power)


/-- Multiplication by a nontrivial cube root fixes the geometric sum.
    Cancellation therefore forces that sum to vanish. -/
theorem contact_three_sum (p : Spine Q e f o) (ab : Abelian Q e f)
    (ru : Radial Q e u) (ne : u≠e) (cu : Cube Q e u e) :
    ∃ i l, Times Q e f u u i ∧ Plus Q e f i u l ∧ Plus Q e f l e o := by
  obtain ⟨i,sq,cube⟩ := cu
  have mul := p.incidence.projective_times p.moves
  have uu := (mul _ _ _).mp sq
  have iu := (mul _ _ _).mp cube
  have op := Seed.moves p.incidence p.moves
  obtain ⟨l,iu'⟩ := op.sum_exists p.origin (product_axis uu) ru
  obtain ⟨s,le⟩ := op.sum_exists p.origin iu'.1 (.inl rfl)
  obtain ⟨m,lu⟩ := p.product iu'.1 ru
  obtain ⟨t,su⟩ := p.product le.1 ru
  have ei := p.right_dist iu' iu uu lu
  have mu := p.right_dist le lu (p.unit_left ru) su
  have ts := p.plus_assoc ei iu' mu (op.commute p.origin le)
  rcases p.split le.1 with zero|live
  · exact ⟨i,l,uu,iu',p.pin zero ▸ le⟩
  exact (ne (p.cancel_right live (ab (ts ▸ su : Times Q e f s u s)) (p.unit_left le.1))).elim

/-- The converse also excludes the unit by anisotropy. -/
theorem contact_three_cube (p : Spine Q e f o) (anc : Anchor Q e)
    (eq : ∃ i l, Times Q e f u u i ∧ Plus Q e f i u l ∧ Plus Q e f l e o) :
    u≠e ∧ Cube Q e u e := by
  obtain ⟨i,l,uu,iu,le⟩ := eq
  have op := Seed.moves p.incidence p.moves
  have ru := (product_axes uu).1
  obtain ⟨v,vu⟩ := p.product (product_axis uu) ru
  obtain ⟨m,lu⟩ := p.product iu.1 ru
  have vi := p.right_dist iu vu uu lu
  have mu := p.right_dist le lu (p.unit_left ru) (p.times_zero_left ru)
  obtain ⟨a,vl⟩ := op.sum_exists p.origin (product_axis vu) iu.1
  have oa := p.plus_assoc vi iu mu vl
  have ve := op.cancel p.origin (op.commute p.origin (oa.symm ▸ vl : Plus Q e f v l o)) le
  have mul := p.incidence.projective_times p.moves
  refine ⟨?_,i,(mul _ _ _).mpr uu,(mul _ _ _).mpr (ve ▸ vu)⟩
  intro he
  have ie := p.incidence.rays.single (he ▸ uu : Times Q e f e e i) (p.unit_left (.inl rfl))
  rw [he,ie] at iu
  exact norm_sum_live p (unit_square p) (square_sum p anc (unit_square p) (unit_square p) iu)
    p.unit (op.commute p.origin le) p.origin

/-- With d=2u and k=1+d, the equation k²+3=0 is exactly
    four times the geometric sum equation at u. -/
theorem contact_three_discriminant (p : Spine Q e f o) (ab : Abelian Q e f)
    (two : Plus Q e f e e h) (three : Plus Q e f e h t)
    (du : Times Q e f h u d) (shift : Plus Q e f e d k) :
    (∃ i l, Times Q e f u u i ∧ Plus Q e f i u l ∧ Plus Q e f l e o) ↔
      ∃ n, Times Q e f k k n ∧ Plus Q e f n t o := by
  have op := Seed.moves p.incidence p.moves
  have ru := (product_axes du).2
  obtain ⟨i,uu⟩ := p.product ru ru
  obtain ⟨l,iu⟩ := op.sum_exists p.origin (product_axis uu) ru
  obtain ⟨a,hh⟩ := p.product two.1 two.1
  obtain ⟨j,ai⟩ := p.product (product_axis hh) (product_axis uu)
  obtain ⟨b,hd⟩ := p.product two.1 (product_axis du)
  obtain ⟨c,al⟩ := p.product (product_axis hh) iu.1
  obtain ⟨q,kk⟩ := p.product shift.1 shift.1
  have dd := product_rectangle p ab du du hh uu ai
  have jb := p.left_dist iu ai (p.associate hh du hd) al
  have cq := script_sign_quadratic_expand p ab two (p.unit_left (.inl rfl)) shift dd hd jb kk
  have four := p.left_dist two (p.unit_right two.1) (p.unit_right two.1) hh
  obtain ⟨w,et⟩ := op.sum_exists p.origin (.inl rfl) three.1
  have aw := p.plus_assoc two three four et
  have ea : Plus Q e f e t a := aw.symm ▸ et
  constructor
  · rintro ⟨i',l',uu',iu',le⟩
    obtain rfl := p.incidence.rays.single uu' uu
    obtain rfl := op.single p.origin iu' iu
    have ca := p.left_dist le al (p.unit_right (product_axis hh)) (p.times_zero_right (product_axis hh))
    obtain ⟨s,qt⟩ := op.sum_exists p.origin cq.1 three.1
    exact ⟨_,kk,p.plus_assoc cq ea qt ca ▸ qt⟩
  rintro ⟨q',kk',qt⟩
  obtain rfl := p.incidence.rays.single kk' kk
  obtain ⟨s,le⟩ := op.sum_exists p.origin iu.1 (.inl rfl)
  obtain ⟨z,az⟩ := p.product (product_axis hh) le.1
  have ca := p.left_dist le al (p.unit_right (product_axis hh)) az
  have oz := p.plus_assoc cq ea qt ca
  have nh : ¬ Origin Q h := fun zero => p.unit (p.double_zero ⟨_,zero,two⟩)
  have nz := p.product_nonzero nh nh hh
  have so := p.cancel_right nz (ab (oz.symm ▸ az : Times Q e f a s o)) (p.times_zero_left (product_axis hh))
  exact ⟨_,_,uu,iu,so ▸ le⟩

/-- The shifted unit collision detects a square root of minus three
    on the recovered axis, without a chosen orientation. -/
theorem contact_three_root_iff (r : ReturnsAt K e f o)
    (two : Plus (Links K) e f e e h) (three : Plus (Links K) e f e h t) :
    (∃ x, Radial (Links K) e x ∧ K x e e ∧ ¬ Adjoint (Links K) e f x x) ↔
      ∃ k n, Times (Links K) e f k k n ∧ Plus (Links K) e f n t o := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have op := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  constructor
  · rintro ⟨x,rx,hit,moved⟩
    obtain ⟨u,shift⟩ := op.sum_exists p.origin re rx
    obtain ⟨a,form,cu⟩ := (ag _ _ _).mp hit
    obtain ⟨_,_,_,only⟩ := form_value p true x e
    have au := (only _ form).trans (only _ (p.unit_form shift)).symm
    rw [au] at cu
    have ne : u≠e := by
      intro eq
      have xo := op.cancel p.origin (eq ▸ shift : Plus (Links K) e f e x e)
        (op.plus_zero re p.origin)
      exact moved (xo.symm ▸ adjoint_zero p)
    obtain ⟨d,du⟩ := p.product two.1 shift.1
    obtain ⟨k,ed⟩ := op.sum_exists p.origin re (product_axis du)
    exact ⟨k,(contact_three_discriminant p ab two three du ed).mp
      (contact_three_sum p ab shift.1 ne cu)⟩
  rintro ⟨k,n,kk,nt⟩
  obtain ⟨d,ed⟩ := op.solve p.origin re (product_axes kk).1
  have rd := ((p.incidence.projective_plus p.moves _ _ _).mpr ed).2.1
  have nh : ¬ Origin (Links K) h := fun zero => p.unit (p.double_zero ⟨_,zero,two⟩)
  obtain ⟨u,ru,uh,_⟩ := p.divide_right two.1 nh rd
  obtain ⟨ne,cu⟩ := contact_three_cube p anc
    ((contact_three_discriminant p ab two three (ab uh) ed).mpr ⟨n,kk,nt⟩)
  obtain ⟨x,shift⟩ := op.solve p.origin re ru
  have rx := ((p.incidence.projective_plus p.moves _ _ _).mpr shift).2.1
  exact ⟨x,rx,(ag _ _ _).mpr ⟨u,p.unit_form shift,cu⟩,
    fun fixed => ne (self_cube_one p anc ab ((adjoint_unit p).add p fixed shift shift) cu)⟩

/-- A square root of minus three is necessarily skew-adjoint,
    and its norm is precisely three. -/
theorem contact_three_skew (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (two : Plus Q e f e e h) (three : Plus Q e f e h t)
    (kk : Times Q e f k k a) (at' : Plus Q e f a t o) :
    ¬ Origin Q k ∧ ∃ j, Adjoint Q e f k j ∧ Plus Q e f k j o ∧ Times Q e f k j t := by
  have op := Seed.moves p.incidence p.moves
  have sh := square_sum p anc (unit_square p) (unit_square p) two
  have st := square_sum p anc (unit_square p) sh three
  have nt := norm_sum_live p (unit_square p) sh p.unit three
  obtain ⟨j,kj⟩ := adjoint_exists p (product_axes kk).1
  obtain ⟨b,jj⟩ := p.product kj.1 kj.1
  have adj := kj.product p kj kk jj
  obtain ⟨s,bt⟩ := op.sum_exists p.origin (product_axis jj) three.1
  have so := adjoint_unique p (adj.add p (norm_square_fixed p st) at' bt) (adjoint_zero p)
  have eq := op.cancel p.origin (op.commute p.origin at')
    (op.commute p.origin (so ▸ bt : Plus Q e f b t o))
  rcases (ordered_heat_square_sign p ab kk jj).mp eq with same|sign
  · have sa : SquareValue Q e f a := ⟨k,k,same.symm ▸ kj,kk⟩
    exact (norm_sum_live p st sa nt (op.commute p.origin at') p.origin).elim
  obtain ⟨_,prod⟩ := p.product kj.radial kj.1
  have val := op.cancel p.origin (p.left_dist sign kk prod (p.times_zero_right kj.radial)) at'
  rw [val] at prod
  exact ⟨(live_factors p ((p.incidence.projective_times p.moves _ _ _).mpr prod) nt).1,
    j,kj,sign,prod⟩

/-- In the presence of the collision the precise remaining obstruction
    to a four-step symmetry is a self-adjoint square root of three. -/
theorem contact_three_fixed_iff (r : ReturnsAt K e f o)
    (two : Plus (Links K) e f e e h) (three : Plus (Links K) e f e h t)
    (hit : ∃ x, Radial (Links K) e x ∧ K x e e ∧ ¬ Adjoint (Links K) e f x x) :
    ordered_cycle K ↔ ∃ b, Adjoint (Links K) e f b b ∧ Times (Links K) e f b b t := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨k,n,kk,nt⟩ := (contact_three_root_iff r two three).mp hit
  obtain ⟨nk,j,kj,opp,prod⟩ := contact_three_skew p anc ab two three kk nt
  apply ((ordered_cycle_iff r).trans (Cycle.roots r).symm).trans
  apply Iff.trans _ (normalizable p ab kj opp nk prod)
  constructor
  · rintro ⟨u,v,out⟩
    exact ⟨u,v,(Cycle.output_iff r).mp out⟩
  rintro ⟨u,v,ph⟩
  exact ⟨u,v,(Cycle.output_iff r).mpr ph⟩

/-- Under a fixed square root of three, the same comparison condition
    is equivalent to the unmarked four-step symmetry of the entire table. -/
theorem contact_three_normalize (r : ReturnsAt K e f o)
    (two : Plus (Links K) e f e e h) (three : Plus (Links K) e f e h t)
    (fixed : Adjoint (Links K) e f b b) (bb : Times (Links K) e f b b t) :
    (∃ x, Radial (Links K) e x ∧ K x e e ∧ ¬ Adjoint (Links K) e f x x) ↔ ordered_cycle K := by
  refine ⟨fun hit => (contact_three_fixed_iff r two three hit).mpr ⟨b,fixed,bb⟩,?_⟩
  intro cycle
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨u,v,out⟩ := (Cycle.roots r).mpr ((ordered_cycle_iff r).mp cycle)
  obtain ⟨uv,unit,sign⟩ := (Cycle.output_iff r).mp out
  obtain ⟨k,ub⟩ := p.product uv.radial fixed.1
  obtain ⟨j,vb⟩ := p.product uv.1 fixed.1
  have kj := product_rectangle p ab ub vb unit bb (p.unit_left three.1)
  have opp := p.right_dist sign ub vb (p.times_zero_left fixed.1)
  obtain ⟨n,kk⟩ := p.product (product_axis ub) (product_axis ub)
  exact (contact_three_root_iff r two three).mpr
    ⟨k,n,kk,p.left_dist opp kk kj (p.times_zero_right (product_axis ub))⟩

/-- A single response at a point of recovered squared radius two
    supplies the needed root. There is no response hypothesis at any
    other point and no assumption of an orientation. -/
theorem contact_three_iff (r : ReturnsAt K e f o)
    (two : Plus (Links K) e f e e h) (yy : Projective.pairing (Links K) e y y h)
    (response : Temperature.Response K e f y 3 2 w) :
    (∃ x, Radial (Links K) e x ∧ K x e e ∧ ¬ Adjoint (Links K) e f x x) ↔ ordered_cycle K := by
  have p := r.spine
  obtain ⟨_,three⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial (Links K) e e from .inl rfl) two.1
  obtain ⟨_,sb,bb⟩ := (ordered_heat_point r yy three).mp ⟨w,response⟩
  exact contact_three_normalize r two three (norm_square_fixed p sb) bb

#print axioms contact_three_sum
#print axioms contact_three_cube
#print axioms contact_three_discriminant
#print axioms contact_three_root_iff
#print axioms contact_three_skew
#print axioms contact_three_fixed_iff
#print axioms contact_three_normalize
#print axioms contact_three_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
