import ReturnProdRecord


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

/-- Three successive cubes above the unit yield six times the middle
    scalar by differences. All three cubes are genuine diagonal outputs. -/
theorem pm_six (s : Start Q e f o)
    (cover : ∀ z, NormBelow Q e f e z → ∀ y, Cube Q e z y → U y)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (two : Plus Q e f e e d) (three : Plus Q e f d e n)
    (eu : NormBelow Q e f e u) (ue : Plus Q e f u e t)
    (dt : Times Q e f d t a) (na : Times Q e f n a x) : U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have re := (adjoint_unit p).1
  have ru := (mc_right s (adjoint_unit p) eu).1
  have rt := ue.1
  have rx := product_axis na
  have cubes (z : X) (ez : NormBelow Q e f e z) : ∃ y, Cube Q e z y ∧ Radial Q e y ∧ U y := by
    have rz := (mc_right s (adjoint_unit p) ez).1
    obtain ⟨b,zz⟩ := p.product rz rz
    obtain ⟨y,bz⟩ := p.product (product_axis zz) rz
    have cy : Cube Q e z y := ⟨b,(mul _ _ _).mpr zz,(mul _ _ _).mpr bz⟩
    exact ⟨y,cy,product_axis bz,cover z ez y cy⟩
  have et := norm_trans p s.from_contact eu (lub_le s (hr_raise s ue))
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
  obtain ⟨i,ui,ri,hi⟩ := cubes u eu
  obtain ⟨j,tj,rj,hj⟩ := cubes t et
  obtain ⟨k,vk,_,hk⟩ := cubes v (norm_trans p s.from_contact et (lub_le s (hr_raise s te)))
  obtain ⟨_,ie⟩ := g.sum_exists p.origin ri re
  obtain ⟨_,je⟩ := g.sum_exists p.origin rj re
  have ij := add_chain p ie eb (cube_plus_unit p two three ue ut ui tj ie nl)
  have jk := add_chain p je ec (cube_plus_unit p two three te tv tj vk je nr)
  exact sub L x M (sub i L j hi hj ij) (sub j M k hj hk jk) lm

/-- Shift the middle scalar by two so that even the lowest of the
    three inputs is at least one. Subtract the same offset at zero. -/
theorem pm_positive_span (s : Start Q e f o)
    (cover : ∀ z, NormBelow Q e f e z → ∀ y, Cube Q e z y → U y)
    (sub : ∀ i j k, U i → U k → Plus Q e f i j k → U j)
    (ox : NormBelow Q e f o x) : U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have rx := (mc_right s (adjoint_zero p) ox).1
  have re := (adjoint_unit p).1
  obtain ⟨d,two⟩ := g.sum_exists p.origin re re
  obtain ⟨n,three⟩ := g.sum_exists p.origin two.1 re
  have se := lub_cone s (lub_le s (lub_unit_positive s))
  have nd := exterior_live p se two
  have nn := exterior_live p (square_sum p s.from_contact se se two) (g.commute p.origin three)
  obtain ⟨a,ra,na,_⟩ := p.divide_left three.1 nn rx
  obtain ⟨t,rt,dt,_⟩ := p.divide_left two.1 nd ra
  have sd := square_sum p s.from_contact se se two
  have sn := square_sum p s.from_contact sd se three
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  have oa := (norm_mul_iff p nc sn nn (p.times_zero_right three.1) na).mp ox
  have ot := (norm_mul_iff p nc sd nd (p.times_zero_right two.1) dt).mp oa
  obtain ⟨u,te⟩ := g.sum_exists p.origin rt re
  have eu : NormBelow Q e f e u := ⟨t,lub_cone s ot,g.commute p.origin te⟩
  obtain ⟨m,ue⟩ := g.sum_exists p.origin te.1 re
  obtain ⟨_,td⟩ := g.sum_exists p.origin rt two.1
  have shift : Plus Q e f t d m := (p.plus_assoc te two ue td).symm ▸ td
  obtain ⟨b,dd⟩ := p.product two.1 two.1
  obtain ⟨c,nb⟩ := p.product three.1 (product_axis dd)
  have uc := pm_six s cover sub two three (norm_refl p re) two dd nb
  obtain ⟨v,dm⟩ := p.product two.1 ue.1
  obtain ⟨z,nv⟩ := p.product three.1 (product_axis dm)
  have uz := pm_six s cover sub two three eu ue dm nv
  have xz := p.left_dist (p.left_dist shift dt dd dm) na nb nv
  exact sub c x z uc uz (g.commute p.origin xz)

/-- The entire self-adjoint scalar line is generated by differences
    of diagonal readings alone, even on the strictly interior side. -/
theorem pm_diagonal_span (h : rf_law (Links K) e o) (s : Start (Links K) e f o)
    (r : ReturnsAt K e f o) (obs : rf_observe (Links K) e K L)
    (sub : ∀ i j k, U i → U k → Plus (Links K) e f i j k → U j)
    (side : (∀ x b, K x x b → U b) ∨
      (∀ x b, UnitInterior (Links K) x → L x x b → U b)) :
    ∀ x, Adjoint (Links K) e f x x → U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have oe := lub_le s (lub_unit_positive s)
  have ee := p.unit_right (adjoint_unit p).1
  have cover : ∀ z, NormBelow (Links K) e f e z → ∀ y, Cube (Links K) e z y → U y := by
    rintro z ez y ⟨a,zz,az⟩
    have oz := norm_trans p s.from_contact oe ez
    have sq := (mul _ _ _).mp zz
    have prod := (mul _ _ _).mp az
    have ey := (mc_root_order h s oe oz ee ee sq prod).mpr ez
    have hit := (mc_output h s obs y).1.mpr ⟨z,a,sq,prod⟩
    rcases side with c|c
    · obtain ⟨w,kw⟩ := (mc_diagonal h s obs ey).mpr hit
      exact c w y kw
    obtain ⟨w,inside,lw⟩ := (mc_ball h s r obs ey).mp hit
    exact c w y inside lw
  intro x fx
  have fo := adjoint_zero p
  rcases lub_total h s fo fx with ox|xo
  · exact pm_positive_span s cover sub ox
  obtain ⟨y,_,xy⟩ := cx_mirror p fx
  have oy := (mc_neg_compare s (g.plus_zero fo.1 p.origin) xy).mpr xo
  exact sub y x o (pm_positive_span s cover sub oy)
    (pm_positive_span s cover sub (norm_refl p fo.1)) (g.commute p.origin xy)

#print axioms pm_six
#print axioms pm_positive_span
#print axioms pm_diagonal_span
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
