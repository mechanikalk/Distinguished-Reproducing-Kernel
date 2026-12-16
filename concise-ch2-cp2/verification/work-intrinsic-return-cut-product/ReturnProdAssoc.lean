import ReturnProdBase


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

variable {V W : X → Prop}

theorem pm_comm (s : Start Q e f o) :
    pm_mul Q e f o U V x ↔ pm_mul Q e f o V U x := by
  constructor
  · rintro ⟨fx,below⟩
    refine ⟨fx,fun b high => below b ⟨high.1,?_⟩⟩
    rintro z ⟨a,c,ua,oa,vc,oc,ac⟩
    exact high.2 z ⟨c,a,vc,oc,ua,oa,cx_ab s ac⟩
  rintro ⟨fx,below⟩
  refine ⟨fx,fun b high => below b ⟨high.1,?_⟩⟩
  rintro z ⟨a,c,va,oa,uc,oc,ac⟩
  exact high.2 z ⟨c,a,uc,oc,va,oa,cx_ab s ac⟩

/-- A bound b on the tested products is nonnegative because zero
    belongs to the input. When y is nonzero, b/y bounds all inputs,
    including those on the negative side. It therefore bounds the hull. -/
theorem pm_residual_signed (s : Start Q e f o)
    (sign : ∀ a, U a → NormBelow Q e f o a ∨ NormBelow Q e f a o)
    (pop : U o) (oy : NormBelow Q e f o y) (fb : Adjoint Q e f b b) :
    (∀ x z, mc_hull Q e f U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) := by
  have p := s.1.spine
  have fo := adjoint_zero p
  have fy := mc_right s fo oy
  constructor
  · exact fun top x z ux ox xy => top x z (mc_in (mc_right s fo ox) ux) ox xy
  intro top x z hx _ xy
  have ob := top o o pop (norm_refl p fo.1) (p.times_zero_left fy.1)
  rcases p.split fy.1 with zero|nz
  · have xo : Times Q e f x o z := p.pin zero ▸ xy
    exact p.incidence.rays.single (p.times_zero_right hx.1.1) xo ▸ ob
  obtain ⟨d,_,yd,_⟩ := p.divide_left fy.1 nz fb.1
  have sy := lub_cone s oy
  have nc : NormsCentral Q e f := unit_central (cx_ab s)
  apply (norm_mul_iff p nc sy nz (cx_ab s xy) yd).mpr
  refine hx.2 d ⟨nr_fixed_div p (cx_ab s) fy fb nz yd,?_⟩
  intro a ua
  rcases sign a ua with oa|ao
  · obtain ⟨w,ay⟩ := p.product (mc_right s fo oa).1 fy.1
    exact (norm_mul_iff p nc sy nz (cx_ab s ay) yd).mp (top a w ua oa ay)
  exact norm_trans p s.from_contact ao
    ((norm_mul_iff p nc sy nz (p.times_zero_right fy.1) yd).mp ob)

theorem pm_residual (h : rf_law Q e o) (s : Start Q e f o)
    (fixed : ∀ x, U x → Adjoint Q e f x x) (pop : U o)
    (oy : NormBelow Q e f o y) (fb : Adjoint Q e f b b) :
    (∀ x z, mc_hull Q e f U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, U x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) :=
  pm_residual_signed s (fun a ua => lub_total h s (adjoint_zero s.1.spine) (fixed a ua))
    pop oy fb

/-- Raw products already have a known sign. Their residual calculation
    requires no total order on the whole line. -/
theorem pm_residual_raw (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (oy : NormBelow Q e f o y) (fb : Adjoint Q e f b b) :
    (∀ x z, pm_mul Q e f o U V x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) ↔
    (∀ x z, pm_raw Q e f o U V x → NormBelow Q e f o x → Times Q e f x y z → NormBelow Q e f z b) := by
  have p := s.1.spine
  have fo := adjoint_zero p
  have oo := norm_refl p fo.1
  refine pm_residual_signed s ?_ ⟨o,o,u.2,oo,v.2,oo,p.times_zero_left fo.1⟩ oy fb
  rintro _ ⟨_,_,_,ox,_,ot,xt⟩
  exact .inl (pm_nonneg s ox ot xt)

/-- Either grouping has exactly the upper bounds of products of three
    nonnegative members. Move the middle pair of parentheses before
    taking the final closure. -/
theorem pm_assoc (s : Start Q e f o) (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) :
    pm_mul Q e f o (pm_mul Q e f o U V) W x ↔
      pm_mul Q e f o U (pm_mul Q e f o V W) x := by
  have p := s.1.spine
  constructor
  · rintro ⟨fx,below⟩
    refine ⟨fx,fun b high => below b ⟨high.1,?_⟩⟩
    rintro d ⟨k,c,hk,ok,wc,oc,kc⟩
    refine (pm_residual_raw s u v oc high.1).mpr ?_ k d hk ok kc
    rintro l t ⟨a,z,ua,oa,vz,oz,az⟩ _ lc
    obtain ⟨j,zc⟩ := p.product (mc_fixed v.1 vz).1 (mc_fixed w.1 wc).1
    exact high.2 t ⟨a,j,ua,oa,pm_intro s vz oz wc oc zc,pm_nonneg s oz oc zc,
      commute_reassociate p az zc lc⟩
  rintro ⟨fx,below⟩
  refine ⟨fx,fun b high => below b ⟨high.1,?_⟩⟩
  rintro d ⟨a,k,ua,oa,hk,ok,ak⟩
  refine (pm_residual_raw s v w oa high.1).mpr ?_ k d hk ok (cx_ab s ak)
  rintro l t ⟨z,c,vz,oz,wc,oc,zc⟩ _ la
  obtain ⟨j,az⟩ := p.product (mc_fixed u.1 ua).1 (mc_fixed v.1 vz).1
  exact high.2 t ⟨j,c,pm_intro s ua oa vz oz az,pm_nonneg s oa oz az,wc,oc,
    p.associate az zc (cx_ab s la)⟩

#print axioms pm_comm
#print axioms pm_residual_signed
#print axioms pm_residual
#print axioms pm_residual_raw
#print axioms pm_assoc
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
