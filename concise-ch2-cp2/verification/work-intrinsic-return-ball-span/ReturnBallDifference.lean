import ReturnBallShift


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

/-- One second difference (k-j)-(j-i), using only observed labels
    and the recovered addition relation. -/
def bs_second (Q : X → X → Prop) (e : X) (U : X → Prop) (x : X) :=
  ∃ i j k l m, U i ∧ U j ∧ U k ∧ Projective.plus Q e i l j ∧ Projective.plus Q e j m k ∧ Projective.plus Q e l x m

def bs_six (Q : X → X → Prop) (e : X) (U : X → Prop) (x : X) :=
  ∃ a b, bs_second Q e U a ∧ bs_second Q e U b ∧ Projective.plus Q e a x b

theorem bs_second_sub (sub : ∀ i j k, U i → U k → Projective.plus Q e i j k → U j)
    {V : X → Prop} (incl : ∀ i, V i → U i) (d : bs_second Q e V x) : U x := by
  obtain ⟨i,j,k,l,m,vi,vj,vk,ij,jk,lm⟩ := d
  exact sub l x m (sub i l j (incl i vi) (incl j vj) ij)
    (sub j m k (incl j vj) (incl k vk) jk) lm

theorem bs_difference (s : Start Q e f o)
    (cover : ∀ z, bs_half Q e f z → ∀ y, Cube Q e z y → U y)
    (two : Plus Q e f e e d) (three : Plus Q e f d e n)
    (eu : bs_half Q e f u) (ue : Plus Q e f u e t)
    (dt : Times Q e f d t a) (na : Times Q e f n a x) : bs_second Q e U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have mul := p.incidence.projective_times p.moves
  have re := (adjoint_unit p).1
  have ru := ((p.incidence.projective_plus p.moves _ _ _).mpr ue).1
  have rt := ue.1
  have rx := product_axis na
  have cubes (z : X) (ez : bs_half Q e f z) : ∃ y, Cube Q e z y ∧ Radial Q e y ∧ U y := by
    have rz : Radial Q e z := by
      obtain ⟨_,_,ad,_⟩ := id ez
      exact ad.radial
    obtain ⟨b,zz⟩ := p.product rz rz
    obtain ⟨y,bz⟩ := p.product (product_axis zz) rz
    have cy : Cube Q e z y := ⟨b,(mul _ _ _).mpr zz,(mul _ _ _).mpr bz⟩
    exact ⟨y,cy,product_axis bz,cover z ez y cy⟩
  have et := bs_next s eu ue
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
  obtain ⟨k,vk,_,hk⟩ := cubes v (bs_next s et te)
  obtain ⟨_,ie⟩ := g.sum_exists p.origin ri re
  obtain ⟨_,je⟩ := g.sum_exists p.origin rj re
  have ij := add_chain p ie eb (cube_plus_unit p two three ue ut ui tj ie nl)
  have jk := add_chain p je ec (cube_plus_unit p two three te tv tj vk je nr)
  have plus := p.incidence.projective_plus p.moves
  exact ⟨i,j,k,L,M,hi,hj,hk,(plus _ _ _).mpr ij,(plus _ _ _).mpr jk,(plus _ _ _).mpr lm⟩


/-- Two triples yield x. Their starting arguments are a and a+x/6. -/
theorem bs_build (h : rf_law Q e o) (s : Start Q e f o)
    (cover : ∀ z, bs_half Q e f z → ∀ y, Cube Q e z y → U y)
    (rx : Radial Q e x) : bs_six Q e U x := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have re := (adjoint_unit p).1
  obtain ⟨d,two⟩ := g.sum_exists p.origin re re
  obtain ⟨n,three⟩ := g.sum_exists p.origin two.1 re
  have se := lub_cone s (lub_le s (lub_unit_positive s))
  have nd := exterior_live p se two
  have nn := exterior_live p (square_sum p s.from_contact se se two) (g.commute p.origin three)
  obtain ⟨a,ra,na,_⟩ := p.divide_left three.1 nn rx
  obtain ⟨t,rt,dt,_⟩ := p.divide_left two.1 nd ra
  obtain ⟨b,v,tb,hb,hv⟩ := bs_shift h s rt
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr tb).2.1
  obtain ⟨i,be⟩ := g.sum_exists p.origin rb re
  obtain ⟨j,ve⟩ := g.sum_exists p.origin tb.1 re
  have tij := add_chain p tb be ve
  obtain ⟨l,di⟩ := p.product two.1 be.1
  obtain ⟨m,dj⟩ := p.product two.1 ve.1
  obtain ⟨c,nl⟩ := p.product three.1 (product_axis di)
  obtain ⟨w,nm⟩ := p.product three.1 (product_axis dj)
  have xc := p.left_dist (p.left_dist tij dt di dj) na nl nm
  exact ⟨c,w,bs_difference s cover two three hb be di nl,
    bs_difference s cover two three hv ve dj nm,(p.incidence.projective_plus p.moves _ _ _).mpr
      (g.commute p.origin xc)⟩

#print axioms bs_second
#print axioms bs_six
#print axioms bs_second_sub
#print axioms bs_difference
#print axioms bs_build
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
