import ReturnMacRootDense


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



/-- Taking the hull of the pointwise cubes gives the least output cut
    for the cubic test. This construction uses no natural bound. -/
theorem mc_root_image (h : rf_law Q e o) (s : Start Q e f o) (u : mc_pos Q e f o U) :
    ∃ V, mc_pos Q e f o V ∧ mc_cubes Q e f o U V ∧
      ∀ W, mc_pos Q e f o W → mc_cubes Q e f o U W → ∀ b, V b → W b := by
  have p := s.1.spine
  have fo := adjoint_zero p
  let D := fun b => ∃ x a, U x ∧ NormBelow Q e f o x ∧ Times Q e f x x a ∧ Times Q e f a x b
  have fixed : ∀ b, D b → Adjoint Q e f b b := by
    rintro _ ⟨_,_,_,ox,xx,ax⟩
    exact mc_right s fo (mc_root_nonneg s ox xx ax)
  have oo := p.times_zero_right fo.1
  have do' : D o := ⟨o,o,u.2,norm_refl p fo.1,oo,oo⟩
  have bound {t j z} (top : lub_upper Q e f U t)
      (tt : Times Q e f t t j) (jt : Times Q e f j t z) : lub_upper Q e f D z := by
    have ot := top.2 o u.2
    refine ⟨mc_right s fo (mc_root_nonneg s ot tt jt),?_⟩
    rintro _ ⟨x,_,ux,ox,xx,ax⟩
    exact (mc_root_order h s ox ot xx ax tt jt).mpr (top.2 x ux)
  obtain ⟨t,top⟩ := u.1.2.1
  obtain ⟨j,z,tt,jt⟩ := mc_root_data s (top.2 o u.2)
  refine ⟨mc_hull Q e f D,
    ⟨mc_close s fixed ⟨o,do'⟩ ⟨z,bound top tt jt⟩,mc_in fo do'⟩,?_,?_⟩
  · intro x a b ox xx ax
    refine ⟨fun ux => mc_in (mc_right s fo (mc_root_nonneg s ox xx ax)) ⟨x,a,ux,ox,xx,ax⟩,?_⟩
    intro vb
    apply (u.1.2.2 x).mpr
    refine ⟨mc_right s fo ox,?_⟩
    intro y up
    have oy := up.2 o u.2
    obtain ⟨k,v,yy,ky⟩ := mc_root_data s oy
    exact (mc_root_order h s ox oy xx ax yy ky).mp (vb.2 v (bound up yy ky))
  intro W w eval b vb
  apply (w.1.2.2 b).mpr
  refine ⟨vb.1,?_⟩
  intro y up
  apply vb.2 y
  refine ⟨up.1,?_⟩
  rintro c ⟨x,a,ux,ox,xx,ax⟩
  exact up.2 c ((eval x a c ox xx ax).mp ux)

/-- When natural marks bound every fixed scalar, cubes separate all
    nonnegative cuts. Consequently the test preserves and reflects
    inclusion, for arbitrary predicates representing the cuts. -/
theorem mc_root_iso {Z : X → Prop} (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f)
    (u : mc_pos Q e f o U) (v : mc_pos Q e f o V)
    (w : mc_pos Q e f o W) (z : mc_pos Q e f o Z)
    (left : mc_cubes Q e f o U V) (right : mc_cubes Q e f o W Z) :
    (∀ x, U x → W x) ↔ (∀ y, V y → Z y) := by
  refine ⟨?_,mc_root_le h s u w left right⟩
  intro sub y vy
  have fy := mc_fixed v.1 vy
  apply (z.1.2.2 y).mpr
  refine ⟨fy,?_⟩
  intro a up
  rcases lub_cases h s up.1 fy with ay|ya
  · obtain ⟨x,b,c,ox,xx,bx,ac,cy⟩ := mc_root_dense h s bound (up.2 o z.2) ay
    have vc := mc_down s v.1 vy (lub_le s cy)
    have wx := sub x ((left x b c ox xx bx).mpr vc)
    exact False.elim (lub_absurd s ac (up.2 c ((right x b c ox xx bx).mp wx)))
  exact ya

/-- The forward map is single valued up to pointwise equivalence. -/
theorem mc_root_forward (h : rf_law Q e o) (s : Start Q e f o)
    (bound : hr_bounded Q e f) (u : mc_pos Q e f o U) :
    ∃ V, mc_pos Q e f o V ∧ mc_cubes Q e f o U V ∧
      ∀ W, mc_pos Q e f o W → mc_cubes Q e f o U W → ∀ b, W b ↔ V b := by
  obtain ⟨V,v,ev,least⟩ := mc_root_image h s u
  refine ⟨V,v,ev,?_⟩
  intro W w ew b
  exact ⟨(mc_root_iso h s bound u w u v ew ev).mp (fun _ => id) b,least W w ew b⟩

#print axioms mc_root_image
#print axioms mc_root_iso
#print axioms mc_root_forward
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
