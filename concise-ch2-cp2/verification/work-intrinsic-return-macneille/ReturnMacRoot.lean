import ReturnMacRootOrder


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



/-- Comparing two targets compares their root cuts in the same direction. -/
theorem mc_root_le {Z : X → Prop} (h : rf_law Q e o) (s : Start Q e f o)
    (u : mc_pos Q e f o U) (w : mc_pos Q e f o W)
    (p : mc_cubes Q e f o U V) (q : mc_cubes Q e f o W Z)
    (sub : ∀ b, V b → Z b) : ∀ x, U x → W x := by
  intro x ux
  rcases lub_total h s (mc_fixed u.1 ux) (adjoint_zero s.1.spine) with xo|ox
  · exact mc_down s w.1 w.2 xo
  obtain ⟨a,b,xx,ax⟩ := mc_root_data s ox
  exact (q x a b ox xx ax).mpr (sub b ((p x a b ox xx ax).mp ux))

/-- The preimage of all nonnegative members under cubing generates
    a cut. Closing it adds no new nonnegative member, since any cube
    above an upper bound can be decreased while remaining above it. -/
theorem mc_root (h : rf_law Q e o) (s : Start Q e f o) (v : mc_pos Q e f o V) :
    ∃ U, mc_pos Q e f o U ∧ mc_cubes Q e f o U V ∧
      ∀ W, mc_pos Q e f o W → mc_cubes Q e f o W V → ∀ x, W x ↔ U x := by
  have p := s.1.spine
  have fo := adjoint_zero p
  have fe := adjoint_unit p
  let D := fun x => NormBelow Q e f o x ∧
    ∃ a b, Times Q e f x x a ∧ Times Q e f a x b ∧ V b
  have fixed : ∀ x, D x → Adjoint Q e f x x := fun _ dx => mc_right s fo dx.1
  have oo := p.times_zero_right fo.1
  have do' : D o := ⟨norm_refl p fo.1,o,o,oo,oo,v.2⟩
  obtain ⟨t,ft,upper⟩ := v.1.2.1
  have top : ∃ b, Adjoint Q e f b b ∧ NormBelow Q e f e b ∧ NormBelow Q e f t b := by
    rcases lub_total h s fe ft with et|te
    · exact ⟨t,ft,et,norm_refl p ft.1⟩
    exact ⟨e,fe,norm_refl p fe.1,te⟩
  obtain ⟨b,fb,eb,tb⟩ := top
  have ub : lub_upper Q e f D b := by
    refine ⟨fb,?_⟩
    rintro x ⟨ox,a,c,xx,ax,vc⟩
    rcases lub_total h s (mc_right s fo ox) fe with xe|ex
    · exact norm_trans p s.from_contact xe eb
    exact norm_trans p s.from_contact ((lim_cube_unit s (lub_cone s ox) xx ax).2 ex)
      (norm_trans p s.from_contact (upper c vc) tb)
  have u : mc_pos Q e f o (mc_hull Q e f D) :=
    ⟨mc_close s fixed ⟨o,do'⟩ ⟨b,ub⟩,mc_in fo do'⟩
  have eval : mc_cubes Q e f o (mc_hull Q e f D) V := by
    intro x a c ox xx ax
    refine ⟨?_,fun vc => mc_in (mc_right s fo ox) ⟨ox,a,c,xx,ax,vc⟩⟩
    intro ux
    have fc := mc_right s fo (mc_root_nonneg s ox xx ax)
    apply (v.1.2.2 c).mpr
    refine ⟨fc,?_⟩
    intro y up
    rcases lub_cases h s up.1 fc with yc|cy
    · obtain ⟨w,j,z,ow,ww,jw,wx,yz⟩ :=
        mc_root_reduce h s ox (up.2 o v.2) xx ax yc
      apply False.elim
      apply lub_absurd s wx
      apply ux.2 w
      refine ⟨mc_right s fo ow,?_⟩
      rintro r ⟨or',i,l,rr,ir,vl⟩
      exact (mc_root_order h s or' ow rr ir ww jw).mp
        (norm_trans p s.from_contact (up.2 l vl) (lub_le s yz))
    exact cy
  refine ⟨_,u,eval,?_⟩
  intro W w q x
  exact ⟨mc_root_le h s w u q eval (fun _ => id) x,mc_root_le h s u w eval q (fun _ => id) x⟩

/-- If both cuts are represented by original scalars, testing every
    cube against them forces an actual cubic equation in the line. -/
theorem mc_actual_root (h : rf_law Q e o) (s : Start Q e f o)
    (ot : NormBelow Q e f o t) (ox : NormBelow Q e f o x)
    (xx : Times Q e f x x a) (ax : Times Q e f a x b)
    (cut : mc_cubes Q e f o (mc_point Q e f x) (mc_point Q e f t)) : b=t := by
  have p := s.1.spine
  have fo := adjoint_zero p
  have ft := mc_right s fo ot
  have bt : NormBelow Q e f b t := (cut x a b ox xx ax).mp (norm_refl p (product_axes xx).1)
  apply norm_antisymm p bt
  rcases lub_cases h s fo ft with pos|zero
  · have px : NormLess Q e o x := by
      rcases lub_total h s ft (adjoint_unit p) with te|et
      · obtain ⟨u,v,tt,ut⟩ := mc_root_data s ot
        have vt := (lim_cube_unit s (lub_cone s ot) tt ut).1 te
        exact norm_strict_left p s.from_contact pos ((cut t u v ot tt ut).mpr vt)
      have oe := lub_unit_positive s
      have ee := p.unit_right (adjoint_unit p).1
      exact norm_strict_left p s.from_contact oe ((cut e e e (lub_le s oe) ee ee).mpr et)
    obtain ⟨w,v,z,sw,ww,vw,_,hi,same⟩ := lim_cube_step h s px pos xx ax
    exact hi.mpr ((cut w v z (lub_nonneg s sw) ww vw).mpr (same.mp bt))
  exact norm_trans p s.from_contact zero (mc_root_nonneg s ox xx ax)

#print axioms mc_root_le
#print axioms mc_root
#print axioms mc_actual_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
