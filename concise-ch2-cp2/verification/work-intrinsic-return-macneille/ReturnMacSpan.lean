import ReturnMacBase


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

/-- The second difference of consecutive cubes is six times the
    middle input. Subtract the middle cube by adding the cube of the
    opposite input, so only closure under addition is required. -/
theorem mc_span (s : Start Q e f o)
    (covers : ∀ x a b, Times Q e f x x a → Times Q e f a x b → U b)
    (add : ∀ x y z, U x → U y → Plus Q e f x y z → U z)
    (rx : Radial Q e x) : U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have plus := p.incidence.projective_plus p.moves
  have cubes (z : X) (rz : Radial Q e z) : ∃ y, Cube Q e z y ∧ Radial Q e y ∧ U y ∧
      ∃ w, U w ∧ Radial Q e w ∧ Plus Q e f y w o := by
    obtain ⟨a,zz⟩ := p.product rz rz
    obtain ⟨y,az⟩ := p.product (product_axis zz) rz
    obtain ⟨v,zv⟩ := g.solve p.origin rz (zero_axis p.origin)
    have vv := cx_negative_mul p zv zv zz
    obtain ⟨w,av⟩ := p.product (product_axis zz) ((plus _ _ _).mpr zv).2.1
    exact ⟨y,⟨a,(mul _ _ _).mpr zz,(mul _ _ _).mpr az⟩,product_axis az,covers z a y zz az,
      w,covers v a w vv av,product_axis av,p.left_dist zv az av (p.times_zero_right (product_axis zz))⟩
  -- Divide first by three and then by two to obtain the middle input t.
  have re := (adjoint_unit p).1
  obtain ⟨d,two⟩ := g.sum_exists p.origin re re
  obtain ⟨n,three⟩ := g.sum_exists p.origin two.1 re
  have se := lub_cone s (lub_le s (lub_unit_positive s))
  have nd := exterior_live p se two
  have nn := exterior_live p (square_sum p s.from_contact se se two) (g.commute p.origin three)
  obtain ⟨a,ra,na,_⟩ := p.divide_left three.1 nn rx
  obtain ⟨t,rt,dt,_⟩ := p.divide_left two.1 nd ra
  obtain ⟨u,eu⟩ := g.solve p.origin re rt
  have ue := g.commute p.origin eu
  have ru := ((plus _ _ _).mpr eu).2.1
  obtain ⟨v,te⟩ := g.sum_exists p.origin rt re
  -- The successive products ut and tv differ by 2t.
  obtain ⟨l,ut⟩ := p.product ru rt
  obtain ⟨r,tv⟩ := p.product rt te.1
  have lr := successive_products_step p two ue te ut tv dt
  obtain ⟨b,nl⟩ := p.product three.1 (product_axis ut)
  obtain ⟨c,nr⟩ := p.product three.1 (product_axis tv)
  have bx := p.left_dist lr nl na nr
  -- L = 1 + 3ut and M = 1 + 3tv satisfy L + x = M.
  obtain ⟨L,eb⟩ := g.sum_exists p.origin re (product_axis nl)
  obtain ⟨M,ec⟩ := g.sum_exists p.origin re (product_axis nr)
  obtain ⟨_,lx⟩ := g.sum_exists p.origin eb.1 rx
  have lm : Plus Q e f L x M := p.plus_assoc eb bx lx ec ▸ lx
  -- For i = u³, j = t³ and k = v³, the two differences are L and M.
  obtain ⟨i,ui,ri,hi,_⟩ := cubes u ru
  obtain ⟨j,tj,rj,_,w,hw,rw,jw⟩ := cubes t rt
  obtain ⟨k,vk,_,hk,_⟩ := cubes v te.1
  obtain ⟨_,ie⟩ := g.sum_exists p.origin ri re
  obtain ⟨_,je⟩ := g.sum_exists p.origin rj re
  have ij := add_chain p ie eb (cube_plus_unit p two three ue ut ui tj ie nl)
  have jk := add_chain p je ec (cube_plus_unit p two three te tv tj vk je nr)
  -- The required sum is (k+w) + (i+w), with w = (−t)³.
  obtain ⟨q,iw⟩ := g.sum_exists p.origin ri rw
  have lq := add_chain p (g.commute p.origin ij) iw jw
  have kw := undo_sum p (g.commute p.origin jk) jw
  have mq := undo_sum p (g.commute p.origin lm) lq
  exact add M q x (add k w M hk hw kw) (add i w q hi hw iw) mq

#print axioms mc_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
