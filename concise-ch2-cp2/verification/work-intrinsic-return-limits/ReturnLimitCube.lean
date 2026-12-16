import ReturnLimitCubeOrder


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

/-- Take the supremum of generated nonnegative w with w³ ≤ t.
    Every nonnegative w on either side of that test bounds the
    supremum from below or above, even when w is not generated. -/
theorem lim_cube_cut (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (st : SquareValue Q e f t) :
    ∃ x, Adjoint Q e f x x ∧
      ∀ w v z, SquareValue Q e f w → Times Q e f w w v → Times Q e f v w z →
        (NormBelow Q e f z t → NormBelow Q e f w x) ∧
        (¬ NormBelow Q e f z t → NormBelow Q e f x w) := by
  have p := s.1.spine
  have fe := adjoint_unit p
  have ft := norm_square_fixed p st
  let U := fun w => cb_constructible Q e f o w ∧ SquareValue Q e f w ∧
    ∃ v z, Times Q e f w w v ∧ Times Q e f v w z ∧ NormBelow Q e f z t
  have oo := p.times_zero_right (zero_axis p.origin)
  have pop : U o := ⟨cb_zero,⟨o,o,adjoint_zero p,oo⟩,o,o,oo,oo,lub_nonneg s st⟩
  have test : ∀ w, cb_constructible Q e f o w → U w ∨ ¬ U w := by
    intro w cw
    have fw := cb_real s cw
    rcases lub_decide_le h s (adjoint_zero p) fw with ow|bad
    · obtain ⟨v,ww⟩ := p.product fw.1 fw.1
      obtain ⟨z,vw⟩ := p.product (product_axis ww) fw.1
      have fz := (fw.product p fw ww ww).product p fw vw (cx_ab s vw)
      rcases lub_decide_le h s fz ft with zt|no
      · exact .inl ⟨cw,lub_cone s ow,v,z,ww,vw,zt⟩
      refine .inr ?_
      rintro ⟨_,_,_,_,aa,ba,le⟩
      obtain rfl := p.incidence.rays.single aa ww
      exact no (p.incidence.rays.single ba vw ▸ le)
    exact .inr (fun uw => bad (lub_nonneg s uw.2.1))
  have top : ∃ b, Adjoint Q e f b b ∧ NormBelow Q e f e b ∧ NormBelow Q e f t b := by
    rcases lub_total h s fe ft with et|te
    · exact ⟨t,ft,et,norm_refl p ft.1⟩
    exact ⟨e,fe,norm_refl p fe.1,te⟩
  obtain ⟨b,fb,eb,tb⟩ := top
  have ub : lub_upper Q e f U b := by
    refine ⟨fb,?_⟩
    rintro w ⟨_,sw,v,z,ww,vw,zt⟩
    rcases lub_total h s (norm_square_fixed p sw) fe with we|ew
    · exact norm_trans p s.from_contact we eb
    exact norm_trans p s.from_contact ((lim_cube_unit s sw ww vw).2 ew)
      (norm_trans p s.from_contact zt tb)
  obtain ⟨x,up,least⟩ := c U (fun _ uw => uw.1) test ⟨o,pop⟩ ⟨b,ub⟩
  refine ⟨x,up.1,?_⟩
  intro w v z sw ww vw
  have fw := norm_square_fixed p sw
  constructor
  · intro zt
    rcases lub_cases h s up.1 fw with xw|wx
    · apply False.elim
      apply lub_decided_dense h s c up.1 fw xw
      intro a ca xa aw
      have fa := cb_real s ca
      have oa := norm_trans p s.from_contact (up.2 o pop) (lub_le s xa)
      have sa := lub_cone s oa
      obtain ⟨j,aa⟩ := p.product fa.1 fa.1
      obtain ⟨k,ja⟩ := p.product (product_axis aa) fa.1
      have kz := lim_cube_mono s sa sw aa ja ww vw (lub_le s aw)
      exact lub_absurd s xa (up.2 a ⟨ca,sa,j,k,aa,ja,norm_trans p s.from_contact kz zt⟩)
    exact wx
  intro no
  refine least w ⟨fw,?_⟩
  rintro a ⟨_,sa,_,_,aa,ja,kt⟩
  rcases lub_total h s (norm_square_fixed p sa) fw with aw|wa
  · exact aw
  exact False.elim (no (norm_trans p s.from_contact (lim_cube_mono s sw sa ww vw aa ja wa) kt))

/-- The separator is positive when the target is positive, since it
    dominates the smaller of the target and the unit. A geometric mean
    refinement then forces equality of the cube and the target. -/
theorem lim_cube_positive (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ot : NormLess Q e o t) :
    ∃ x a, NormLess Q e o x ∧ Times Q e f x x a ∧ Times Q e f a x t := by
  have p := s.1.spine
  have st := lub_cone s (lub_le s ot)
  have ft := norm_square_fixed p st
  obtain ⟨x,fx,sep⟩ := lim_cube_cut h s c st
  have ox : NormLess Q e o x := by
    rcases lub_total h s ft (adjoint_unit p) with te|et
    · obtain ⟨u,tt⟩ := p.product ft.1 ft.1
      obtain ⟨v,ut⟩ := p.product (product_axis tt) ft.1
      exact norm_strict_left p s.from_contact ot
        ((sep t u v st tt ut).1 ((lim_cube_unit s st tt ut).1 te))
    have ee := p.unit_right (show Radial Q e e from .inl rfl)
    have se : SquareValue Q e f e := ⟨e,e,adjoint_unit p,ee⟩
    exact norm_strict_left p s.from_contact (lub_unit_positive s) ((sep e e e se ee ee).1 et)
  obtain ⟨a,xx⟩ := p.product fx.1 fx.1
  obtain ⟨b,ax⟩ := p.product (product_axis xx) fx.1
  obtain ⟨w,v,z,sw,ww,vw,lo,hi,same⟩ := lim_cube_step h s ox ot xx ax
  have side := sep w v z sw ww vw
  have fb := (fx.product p fx xx xx).product p fx ax (cx_ab s ax)
  rcases lub_decide_le h s fb ft with bt|no
  · have eq := norm_antisymm p bt (hi.mpr (side.1 (same.mp bt)))
    exact ⟨x,a,ox,xx,eq ▸ ax⟩
  exact False.elim (no (lo.mpr (side.2 (fun zt => no (same.mpr zt)))))

theorem lim_cube_nonneg (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (st : SquareValue Q e f t) :
    ∃ x a, SquareValue Q e f x ∧ Times Q e f x x a ∧ Times Q e f a x t := by
  have p := s.1.spine
  rcases lub_cases h s (adjoint_zero p) (norm_square_fixed p st) with ot|to
  · obtain ⟨x,a,ox,xx,ax⟩ := lim_cube_positive h s c ot
    exact ⟨x,a,lub_cone s (lub_le s ox),xx,ax⟩
  have oo := p.times_zero_right (zero_axis p.origin)
  have eq := norm_antisymm p (lub_nonneg s st) to
  exact ⟨o,o,⟨o,o,adjoint_zero p,oo⟩,oo,eq ▸ oo⟩

/-- Every self-adjoint scalar has a self-adjoint cube root. -/
theorem lim_cube_root (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o)
    (ft : Adjoint Q e f t t) :
    ∃ x a, Adjoint Q e f x x ∧ Times Q e f x x a ∧ Times Q e f a x t := by
  have p := s.1.spine
  rcases cb_sign h s ft with st|⟨u,tu,su⟩
  · obtain ⟨x,a,sx,xx,ax⟩ := lim_cube_nonneg h s c st
    exact ⟨x,a,norm_square_fixed p sx,xx,ax⟩
  obtain ⟨y,a,sy,yy,ay⟩ := lim_cube_nonneg h s c su
  obtain ⟨x,fx,yx⟩ := cx_mirror p (norm_square_fixed p sy)
  obtain ⟨b,ax⟩ := p.product (product_axis yy) fx.1
  have ub := p.left_dist yx ay ax (p.times_zero_right (product_axis yy))
  have g := Seed.moves p.incidence p.moves
  have eq := g.cancel p.origin ub (g.commute p.origin tu)
  exact ⟨x,a,fx,cx_negative_mul p yx yx yy,eq ▸ ax⟩

theorem lim_cube (h : rf_law Q e o) (s : Start Q e f o) (c : lub_decided Q e f o) :
    cb_cube Q e f := by
  have p := s.1.spine
  have fe := adjoint_unit p
  obtain ⟨d,ee⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin fe.1 fe.1
  obtain ⟨x,y,_,xx,yx⟩ := lim_cube_root h s c (fe.add p fe ee ee)
  exact ⟨x,y,d,xx,yx,ee⟩

#print axioms lim_cube_cut
#print axioms lim_cube_positive
#print axioms lim_cube_nonneg
#print axioms lim_cube_root
#print axioms lim_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
