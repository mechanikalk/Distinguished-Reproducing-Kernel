import ReturnBallBase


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
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {L : X → X → X → Prop}
variable {s n g : X}


variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}


/-- Write b = x+y, n = xy and q = x²+xy+y². If x³=y³=d,
    multiplying q by either x or y gives the same d+nb. Distinctness
    forces q=0. Consequently b²=n and d+b³=0. -/
theorem bs_branch_sum (p : Spine Q e f o) (ab : Abelian Q e f)
    (ne : x ≠ y) (sum : Plus Q e f x y b) (xx : Times Q e f x x a)
    (ax : Times Q e f a x d) (yy : Times Q e f y y c) (cy : Times Q e f c y d) :
    ∃ w, Cube Q e b w ∧ Plus Q e f d w o := by
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have rx := (product_axes xx).1
  have ry := (product_axes yy).1
  obtain ⟨n,xy⟩ := p.product rx ry
  obtain ⟨u,xb⟩ := p.product rx sum.1
  obtain ⟨v,yb⟩ := p.product ry sum.1
  have an := p.left_dist sum xx xy xb
  have nc := p.left_dist sum (ab xy) yy yb
  obtain ⟨q,av⟩ := g.sum_exists p.origin (product_axis xx) (product_axis yb)
  obtain ⟨_,uc'⟩ := g.sum_exists p.origin (product_axis xb) (product_axis yy)
  have uc : Plus Q e f u c q := p.plus_assoc an nc uc' av ▸ uc'
  obtain ⟨w,nb⟩ := p.product (product_axis xy) sum.1
  obtain ⟨_,xv'⟩ := p.product rx (product_axis yb)
  obtain ⟨_,yu'⟩ := p.product ry (product_axis xb)
  have xv : Times Q e f x v w := (p.mul_assoc xy yb nb xv').symm ▸ xv'
  have yu : Times Q e f y u w := (p.mul_assoc (ab xy) xb nb yu').symm ▸ yu'
  obtain ⟨_,xq⟩ := p.product rx av.1
  obtain ⟨_,yq⟩ := p.product ry av.1
  have dw := p.left_dist av (ab ax) xv xq
  have wd := p.left_dist uc yu (ab cy) yq
  have same := g.single p.origin dw (g.commute p.origin wd)
  have zero : Origin Q q := by
    rcases p.split av.1 with z|nz
    · exact z
    exact False.elim (ne (p.cancel_right nz (same ▸ xq) yq))
  have xzero : Times Q e f x q q := (p.pin zero).symm ▸ p.times_zero_right rx
  have endpt := p.incidence.rays.single xq xzero
  obtain ⟨_,bb⟩ := p.product sum.1 sum.1
  have uv := p.left_dist sum (ab xb) (ab yb) bb
  have eq := p.plus_assoc (g.commute p.origin an) av uv (g.plus_zero (product_axis xy) zero)
  have sq : Times Q e f b b n := eq ▸ bb
  exact ⟨w,⟨n,(mul _ _ _).mpr sq,(mul _ _ _).mpr nb⟩,(endpt.trans (p.pin zero)) ▸ dw⟩

/-- A self-adjoint cube with preimage in the trace half-plane has
    either a positive real preimage or a negative cube of magnitude
    strictly greater than one, witnessed by the trace itself. -/
theorem bs_real_branches (h : rf_law Q e o) (s : Start Q e f o) (td : Cube Q e t d)
    (fd : Adjoint Q e f d d) (half : bs_half Q e f t) :
    (Adjoint Q e f t t ∧ NormLess Q e o t) ∨
      ∃ b w, NormLess Q e e b ∧ Cube Q e b w ∧ Plus Q e f d w o := by
  have p := s.1.spine
  have ab : Abelian Q e f := cx_ab s
  obtain ⟨u,b,ad,tr,eb⟩ := half
  rcases axis_split p ad.radial ad.1 with eq|ne
  · subst u
    refine .inl ⟨ad,?_⟩
    rcases lub_cases h s (adjoint_zero p) ad with ot|to'
    · exact ot
    have oo := (Seed.moves p.incidence p.moves).plus_zero (adjoint_zero p).1 p.origin
    have bo := positive_below_add p s.from_contact to' to' tr oo
    exact False.elim (lub_absurd s eb (norm_trans p s.from_contact bo
      (lub_le s (lub_unit_positive s))))
  obtain ⟨a,square,cube⟩ := td
  have mul := p.incidence.projective_times p.moves
  have tt := (mul _ _ _).mp square
  have at' := (mul _ _ _).mp cube
  obtain ⟨c,uu⟩ := p.product ad.1 ad.1
  obtain ⟨_,cu⟩ := p.product (product_axis uu) ad.1
  have eq := adjoint_unique p ((ad.product p ad tt uu).product p ad at' (ab cu)) fd
  obtain ⟨w,bw,dw⟩ := bs_branch_sum p ab ne tr tt at' uu (eq ▸ cu)
  exact .inr ⟨b,w,eb,bw,dw⟩

#print axioms bs_branch_sum
#print axioms bs_real_branches
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
