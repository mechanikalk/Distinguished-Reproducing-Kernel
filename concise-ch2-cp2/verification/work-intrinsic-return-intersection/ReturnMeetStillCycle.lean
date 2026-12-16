import ReturnMeetStillAnswers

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


/-- Squaring removes every transposition simultaneously. -/
theorem mt_st_square (sym : ∀ x y, Q x y → Q y x) (m : Generation.Parallel Q M) :
    mt_st_rot Q (Chain M M) := by
  refine ⟨chain_parallel m m,?_⟩
  intro a b d
  obtain ⟨U,V,W,uv,uw,vw,r,s,t,h⟩ := mt_st_permute sym d m
  rcases r with rfl|rfl|rfl <;> rcases s with rfl|rfl|rfl <;> rcases t with rfl|rfl|rfl
  all_goals try first | exact (uv rfl).elim | exact (uw rfl).elim | exact (vw rfl).elim
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.1)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).1)
      ((h _ _ xz).2.1.trans (h _ _ zy).2.2)
  · left
    rintro x y ⟨z,xz,zy⟩
    exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.1)
      ((h _ _ xz).2.1.trans (h _ _ zy).1)
  · right
    right
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.1,
      (h _ _ xz).2.1.trans (h _ _ zy).2.2,(h _ _ xz).2.2.trans (h _ _ zy).1⟩
  · right
    left
    rintro x y ⟨z,xz,zy⟩
    exact ⟨(h _ _ xz).1.trans (h _ _ zy).2.2,
      (h _ _ xz).2.1.trans (h _ _ zy).1,(h _ _ xz).2.2.trans (h _ _ zy).2.1⟩
  left
  rintro x y ⟨z,xz,zy⟩
  exact mt_st_same sym d ((h _ _ xz).1.trans (h _ _ zy).2.2)
    ((h _ _ xz).2.1.trans (h _ _ zy).2.1)

/-- A change of answer anywhere excludes a fixed answer everywhere
on the same direction. -/
theorem mt_st_mobile (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : mt_st_rot Q M) (uv : M u v) (h : ¬ Same Q a u v) :
    ∀ x y, M x y → ¬ Same Q a x y := by
  intro x y xy p
  have r := p a (.inl rfl)
  have s := p b (.inr d.2.2.2.2.1)
  rcases m.2 a b d with g|g|g
  · exact h (g _ _ uv)
  · obtain ⟨ab,bq,qa⟩ := g x y xy
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · exact mt_st_disjoint sym d (r.mp xa) (ab.mp xa)
    · exact bq.mp xb _ (.inr d.2.2.2.2.1) (s.mp xb)
    exact q _ (.inl rfl) (r.mpr (qa.mp q))
  obtain ⟨aq,ba,qb⟩ := g x y xy
  rcases d.2.2.2.2.2.2 x with xa|xb|q
  · exact aq.mp xa _ (.inl rfl) (r.mp xa)
  · exact mt_st_disjoint sym d (ba.mp xb) (s.mp xb)
  exact q _ (.inr d.2.2.2.2.1) (s.mpr (qb.mp q))

#print axioms mt_st_square
#print axioms mt_st_mobile
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

