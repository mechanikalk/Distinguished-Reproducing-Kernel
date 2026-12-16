import OrderedSplitParts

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

theorem ordered_split_difference (p : Spine Q e f o) (aa : A.val a)
    (bb : B.val b) (s : Plus Q e f b u a) :
    (polar_code_add p A (polar_code_neg p B)).val u := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,rn,n,_⟩ := (polar_code_neg p B).property
  obtain ⟨_,sum⟩ := op.sum_exists p.origin (polar_code_radial aa) rn
  have ru := ((p.incidence.projective_plus p.moves _ _ _).mpr s).2.1
  have h := p.plus_assoc (op.commute p.origin s) ((polar_code_neg_read p bb).mp n) sum
    (op.plus_zero ru p.origin)
  exact (polar_code_add_read p aa n).mpr (h ▸ sum)

theorem ordered_split_add (p : Spine Q e f o) (x : ordered_split_pair p I T A B)
    (y : ordered_split_pair p I U C D) :
    ordered_split_pair p I (polar_code_add p T U)
      (polar_code_add p A C) (polar_code_add p B D) := by
  obtain ⟨_,_,ii,_⟩ := I.property
  obtain ⟨_,_,tt,_⟩ := T.property
  obtain ⟨_,_,uu,_⟩ := U.property
  obtain ⟨_,_,aa,_⟩ := A.property
  obtain ⟨_,_,bb,_⟩ := B.property
  obtain ⟨_,_,cc,_⟩ := C.property
  obtain ⟨_,_,dd,_⟩ := D.property
  have ct := (ordered_split_read p ii tt aa bb).mp x
  have cu := (ordered_split_read p ii uu cc dd).mp y
  obtain ⟨_,_,_,xy,⟨ac,bd⟩,sum⟩ := ct.sum p cu
  exact (ordered_split_read p ii ((polar_code_add_read p tt uu).mpr xy)
    ((polar_code_add_read p aa cc).mpr ac) ((polar_code_add_read p bb dd).mpr bd)).mpr sum

theorem ordered_split_mul (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : ordered_phase p I) (x : ordered_split_pair p I T A B)
    (y : ordered_split_pair p I U C D) :
    let mul := polar_code_mul p
    let add := polar_code_add p
    ordered_split_pair p I (mul T U)
      (add (mul A C) (polar_code_neg p (mul B D))) (add (mul A D) (mul B C)) := by
  intro mul add
  obtain ⟨_,_,ii,_⟩ := I.property
  obtain ⟨_,_,tt,_⟩ := T.property
  obtain ⟨_,_,uu,_⟩ := U.property
  obtain ⟨_,_,aa,_⟩ := A.property
  obtain ⟨_,_,bb,_⟩ := B.property
  obtain ⟨_,_,cc,_⟩ := C.property
  obtain ⟨_,_,dd,_⟩ := D.property
  have ct := (ordered_split_read p ii tt aa bb).mp x
  have cu := (ordered_split_read p ii uu cc dd).mp y
  obtain ⟨_,_,_,xy,⟨_,_,_,_,ac,bd,ad,bc,sub,sum⟩,pr⟩ :=
    ct.product p ab (ordered_split_axis p ii ph) cu
  have real := ordered_split_difference p ((polar_code_mul_read p aa cc).mpr ac)
    ((polar_code_mul_read p bb dd).mpr bd) sub
  have imag := (polar_code_add_read p ((polar_code_mul_read p aa dd).mpr ad)
    ((polar_code_mul_read p bb cc).mpr bc)).mpr sum
  exact (ordered_split_read p ii ((polar_code_mul_read p tt uu).mpr xy) real imag).mpr pr

variable {J L M N : polar_code_carrier (Links K) e}

theorem ordered_split_star (r : ReturnsAt K e f o) (ph : ordered_phase r.spine J)
    (x : ordered_split_pair r.spine J L M N) :
    ordered_split_pair r.spine J (polar_code_star r.spine L) M (polar_code_neg r.spine N) := by
  have p := r.spine
  have R := polar_code_equivalence (Links K) e
  obtain ⟨_,_,_,_,_,comm,_,_,_,sa,sm,_⟩ := polar_code_laws r
  obtain ⟨fa,fb,eq⟩ := x
  have imag : eqc (polar_code_star p (polar_code_mul p J N))
      (polar_code_mul p J (polar_code_neg p N)) :=
    R.trans (sm J N) (R.trans (polar_code_prod p ph.1 fb)
      (R.trans (polar_code_mul_neg r J N)
      (R.trans (polar_code_opposite p (comm J N))
      (R.trans (R.symm (polar_code_mul_neg r N J)) (comm _ _)))))
  refine ⟨fa,R.trans (polar_code_star_neg r N) (polar_code_opposite p fb),?_⟩
  exact R.trans (R.symm (R.trans (sa M _) (polar_code_sum p fa imag))) (polar_code_conj p eq)

#print axioms ordered_split_difference
#print axioms ordered_split_add
#print axioms ordered_split_mul
#print axioms ordered_split_star
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
