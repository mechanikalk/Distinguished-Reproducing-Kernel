import ReturnMacRoot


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
variable {E F O I J : Y} {U : X → Prop} {V W : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}



/-- If a nonnegative scalar is any cubic value, it is a cube of a
    nonnegative scalar. Taking the squared magnitude removes the phase,
    then taking the nonnegative square root recovers the cubic value. -/
theorem mc_root_magnitude (h : rf_law Q e o) (s : Start Q e f o)
    (oc : NormBelow Q e f o c) (xc : Cube Q e x c) :
    ∃ w v, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w c := by
  have p := s.1.spine
  have mul := p.incidence.projective_times p.moves
  have sc := lub_cone s oc
  have fc := norm_square_fixed p sc
  have rx : Radial Q e x := by
    obtain ⟨_,xx,_⟩ := xc
    exact xx.1
  obtain ⟨y,adj⟩ := adjoint_exists p rx
  obtain ⟨d,xy⟩ := p.product rx adj.1
  obtain ⟨t,cc⟩ := p.product fc.1 fc.1
  have dt := Range.cube_magnitude p (cx_ab s) xc adj xy fc cc
  obtain ⟨w,sw,ww⟩ := ge_root h s (show SquareValue Q e f d from ⟨x,y,adj,xy⟩)
  obtain ⟨z,dw⟩ := p.product (product_axis ww) (norm_square_fixed p sw).1
  have wz : Cube Q e w z := ⟨d,(mul _ _ _).mpr ww,(mul _ _ _).mpr dw⟩
  have zz := cube_product p (cx_ab s) ww wz wz dt
  have ow := lub_nonneg s sw
  have sz := lub_cone s (mc_root_nonneg s ow ww dw)
  exact ⟨w,d,ow,ww,ordered_heat_root_unique p (cx_ab s) sz sc zz cc ▸ dw⟩

/-- On the unit interval the previous result on compact column
    values gives a nonnegative cube in every open subinterval. -/
theorem mc_root_unit_dense (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) (oa : NormBelow Q e f o a)
    (ab : NormLess Q e a b) (be : NormBelow Q e f b e) :
    ∃ w v c, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w c ∧
      NormLess Q e a c ∧ NormLess Q e c b := by
  obtain ⟨c,ac,cb,⟨_,_,_,xc⟩,_⟩ := hr_dense h s bound oa ab be
  have oc := norm_trans s.1.spine s.from_contact oa (lub_le s ac)
  obtain ⟨w,v,ow,ww,vw⟩ := mc_root_magnitude h s oc xc
  exact ⟨w,v,c,ow,ww,vw,ac,cb⟩

theorem mc_root_scale (s : Start Q e f o) (sd : SquareValue Q e f d)
    (nd : ¬ Origin Q d) (dx : Times Q e f d x a) (dy : Times Q e f d y b) :
    NormLess Q e a b ↔ NormLess Q e x y := by
  have p := s.1.spine
  have le := norm_mul_iff p (unit_central (cx_ab s)) sd nd dx dy
  have ge := norm_mul_iff p (unit_central (cx_ab s)) sd nd dy dx
  constructor
  · intro lt
    exact lub_lt s (le.mp (lub_le s lt)) (fun eq =>
      lub_absurd s lt (ge.mpr (eq ▸ norm_refl p (product_axes dx).2)))
  intro lt
  exact lub_lt s (le.mpr (lub_le s lt)) (fun eq =>
    lub_absurd s lt (ge.mp (eq ▸ norm_refl p (product_axis dx))))

/-- Above the unit, divide the interval by the cube of its right
    endpoint. After finding a cube inside the scaled interval, multiply
    its argument by the original right endpoint. -/
theorem mc_root_dense (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) (oa : NormBelow Q e f o a) (ab : NormLess Q e a b) :
    ∃ w v c, NormBelow Q e f o w ∧ Times Q e f w w v ∧ Times Q e f v w c ∧
      NormLess Q e a c ∧ NormLess Q e c b := by
  have p := s.1.spine
  have mul := p.incidence.projective_times p.moves
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  have ob := norm_strict_right p s.from_contact oa ab
  have sb := lub_cone s (lub_le s ob)
  have fb := norm_square_fixed p sb
  rcases lub_total h s fb (adjoint_unit p) with be|eb
  · exact mc_root_unit_dense h s bound oa ab be
  obtain ⟨u,d,bb,ub⟩ := mc_root_data s (lub_le s ob)
  have bd := (lim_cube_unit s sb bb ub).2 eb
  have od := norm_strict_left p s.from_contact ob bd
  have sd := lub_cone s (lub_le s od)
  have nd := lub_live s od
  have rd := (norm_square_fixed p sd).1
  obtain ⟨x,_,dx,_⟩ := p.divide_left rd nd (norm_square_fixed p (lub_cone s oa)).1
  obtain ⟨y,_,dy,_⟩ := p.divide_left rd nd fb.1
  have ox := (norm_mul_iff p nc sd nd (p.times_zero_right rd) dx).mp oa
  have xy := (mc_root_scale s sd nd dx dy).mp ab
  have ye := (norm_mul_iff p nc sd nd dy (p.unit_right rd)).mp bd
  obtain ⟨l,r,t,ol,ll,rl,xt,ty⟩ := mc_root_unit_dense h s bound ox xy ye
  obtain ⟨w,bl⟩ := p.product fb.1 (norm_square_fixed p (lub_cone s ol)).1
  have ow := lub_nonneg s (square_product p nc sb (lub_cone s ol) bl)
  obtain ⟨v,c,ww,vw⟩ := mc_root_data s ow
  have dt := cube_product p (cx_ab s) bl ⟨u,(mul _ _ _).mpr bb,(mul _ _ _).mpr ub⟩
    ⟨r,(mul _ _ _).mpr ll,(mul _ _ _).mpr rl⟩
    ⟨v,(mul _ _ _).mpr ww,(mul _ _ _).mpr vw⟩
  exact ⟨w,v,c,ow,ww,vw,(mc_root_scale s sd nd dx dt).mpr xt,
    (mc_root_scale s sd nd dt dy).mpr ty⟩

#print axioms mc_root_magnitude
#print axioms mc_root_unit_dense
#print axioms mc_root_scale
#print axioms mc_root_dense
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
