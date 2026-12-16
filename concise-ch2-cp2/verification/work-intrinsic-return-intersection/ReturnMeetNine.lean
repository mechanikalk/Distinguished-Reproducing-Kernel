import ReturnMeetRoute
import ReturnMeetOdd
import ReturnMeetMate

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}

variable {g : X}

theorem mt_separate (xv : Same Q a x v) (yw : Same Q a y w) (ne : ¬ Same Q a v w) :
    ¬ SameRow Q x y :=
  fun row => ne fun t rt => (xv t rt).symm.trans ((row t).trans (yw t rt))

/-- The independently movable projections give three by three
different cells. A fixed-point-free pairing of these nine rows
is impossible. The labels themselves need not be separated. -/
theorem mt_nine (sym : ∀ x y, Q x y → Q y x)
    (cover : ∀ x, ∃ a b, mt_st_dir Q a b ∧ (x=a ∨ x=b))
    (rotate : ∀ a b, mt_st_dir Q a b → ∃ T, mt_st_rot Q T ∧ ∀ x y, T x y → ¬ Same Q a x y)
    (ab : mt_st_dir Q a b) (fg : mt_st_dir Q f g)
    (isolate : ∀ x, Same Q a e x → Same Q f e x → x=e)
    (r : mt_st_rot Q M) (move : ∀ x y, M x y → ¬ Same Q a x y)
    (keep : ∀ x y, M x y → Same Q f x y)
    (s : mt_st_rot Q N) (swing : ∀ x y, N x y → ¬ Same Q f x y)
    (hold : ∀ x y, N x y → Same Q a x y) : False := by
  obtain ⟨u,eu⟩ := r.1.total e
  obtain ⟨v,uv⟩ := r.1.total u
  obtain ⟨w,ew⟩ := s.1.total e
  obtain ⟨t,wt⟩ := s.1.total w
  obtain ⟨p01,p02,p12⟩ := mt_distinct sym ab r move eu uv
  obtain ⟨q01,q02,q12⟩ := mt_distinct sym fg s swing ew wt
  have cell (i j : X) : ∃ z, Same Q a z i ∧ Same Q f z j := by
    obtain ⟨_,z,_,_,zi,jz⟩ := mt_route sym ab r move keep j i
    exact ⟨z,zi,fun t rt => (jz t rt).symm⟩
  have pair {x y i j : X} (xi : Same Q a i x) (yj : Same Q f j x)
      (ai : Same Q a y i) (bj : Same Q f y j) : SameRow Q x y :=
    mt_single sym ab fg isolate r move keep s swing hold
      (fun t rt => (xi t rt).symm.trans (ai t rt).symm)
      (fun t rt => (yj t rt).symm.trans (bj t rt).symm)
  obtain ⟨z00,a00,b00⟩ := cell e e
  obtain ⟨z01,a01,b01⟩ := cell e w
  obtain ⟨z02,a02,b02⟩ := cell e t
  obtain ⟨z10,a10,b10⟩ := cell u e
  obtain ⟨z11,a11,b11⟩ := cell u w
  obtain ⟨z12,a12,b12⟩ := cell u t
  obtain ⟨z20,a20,b20⟩ := cell v e
  obtain ⟨z21,a21,b21⟩ := cell v w
  obtain ⟨z22,a22,b22⟩ := cell v t
  obtain ⟨link,total,flip,one,respect,apart⟩ := mt_mates sym cover rotate
  refine mt_odd (a:=z00) (b:=z01) (c:=z02) (d:=z10) (f:=z11) (g:=z12) (h:=z20) (i:=z21) (j:=z22)
    link total flip one respect apart ?_ ?_
  · intro x
    rcases mt_visit sym ab r move eu uv x with h|h|h <;>
      rcases mt_visit sym fg s swing ew wt x with k|k|k
    · exact .inl (pair h k a00 b00)
    · exact .inr (.inl (pair h k a01 b01))
    · exact .inr (.inr (.inl (pair h k a02 b02)))
    · exact .inr (.inr (.inr (.inl (pair h k a10 b10))))
    · exact .inr (.inr (.inr (.inr (.inl (pair h k a11 b11)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl (pair h k a12 b12))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl (pair h k a20 b20)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (pair h k a21 b21))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (pair h k a22 b22))))))))
  exact ⟨mt_separate b00 b01 q01,
    mt_separate b00 b02 q02,
    mt_separate a00 a10 p01,
    mt_separate a00 a11 p01,
    mt_separate a00 a12 p01,
    mt_separate a00 a20 p02,
    mt_separate a00 a21 p02,
    mt_separate a00 a22 p02,
    mt_separate b01 b02 q12,
    mt_separate a01 a10 p01,
    mt_separate a01 a11 p01,
    mt_separate a01 a12 p01,
    mt_separate a01 a20 p02,
    mt_separate a01 a21 p02,
    mt_separate a01 a22 p02,
    mt_separate a02 a10 p01,
    mt_separate a02 a11 p01,
    mt_separate a02 a12 p01,
    mt_separate a02 a20 p02,
    mt_separate a02 a21 p02,
    mt_separate a02 a22 p02,
    mt_separate b10 b11 q01,
    mt_separate b10 b12 q02,
    mt_separate a10 a20 p12,
    mt_separate a10 a21 p12,
    mt_separate a10 a22 p12,
    mt_separate b11 b12 q12,
    mt_separate a11 a20 p12,
    mt_separate a11 a21 p12,
    mt_separate a11 a22 p12,
    mt_separate a12 a20 p12,
    mt_separate a12 a21 p12,
    mt_separate a12 a22 p12,
    mt_separate b20 b21 q01,
    mt_separate b20 b22 q02,
    mt_separate b21 b22 q12⟩

#print axioms mt_separate
#print axioms mt_nine
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
