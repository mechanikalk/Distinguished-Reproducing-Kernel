import ReturnBisectNested
import ReturnBisectFrom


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

variable {W : Nat → X → X → Prop}

/-- Forgetting the numbers of the intervals of a path gives a chain. -/
theorem dy_path_chain (s : Start Q e f o) (path : dy_path Q e o W) :
    dy_chain Q e o (fun a b => ∃ n, W n a b) := by
  have test := norm_test s.1.spine s.from_contact
  refine ⟨⟨0,path.1⟩,?_,?_,?_⟩
  · rintro a b ⟨n,ab⟩
    obtain ⟨oa,be⟩ := dy_from_nested s path (Nat.zero_le n) path.1 ab
    exact ⟨(test o a).mpr oa,(dy_valid s path ab).2.2.1,(test b e).mpr be⟩
  · rintro a b u v ⟨n,ab⟩ ⟨m,uv⟩
    rcases Nat.le_total n m with nm|mn
    · obtain ⟨au,vb⟩ := dy_from_nested s path nm ab uv
      exact .inl ⟨(test a u).mpr au,(test v b).mpr vb⟩
    obtain ⟨ua,bv⟩ := dy_from_nested s path mn uv ab
    exact .inr ⟨(test u a).mpr ua,(test b v).mpr bv⟩
  rintro a b ⟨n,ab⟩
  obtain ⟨u,v,uv,_⟩ := path.2.1 (n+1)
  exact ⟨u,v,⟨n+1,uv⟩,path.2.2 n a b u v ab uv⟩

/-- A unique common point for the numbered intervals also meets every
    extra interval in the chain. Otherwise one of that interval's
    endpoints would be a second common point of the path. -/
theorem dy_extend (h : rf_law Q e o) (s : Start Q e f o) (d : dy_chain Q e o D)
    (path : dy_path Q e o W) (inside : ∀ n a b, W n a b → D a b)
    (hit : dy_meets Q e W x) (only : ∀ y, dy_meets Q e W y → y=x) :
    dy_common Q e D x := by
  have p := s.1.spine
  have test := norm_test p s.from_contact
  have fx := norm_square_fixed p (lub_cone s ((test o x).mp (hit 0 o e path.1).1))
  intro a b ab
  obtain ⟨oa,le,_⟩ := d.2.1 a b ab
  have weak := (test a b).mp le
  have fa := norm_square_fixed p (lub_cone s ((test o a).mp oa))
  have fb := norm_square_fixed p (lub_cone s (norm_trans p s.from_contact ((test o a).mp oa) weak))
  have contains (miss : ¬ dy_in Q e a b x) (n : Nat) (u v : X) (uv : W n u v) :
      NormBelow Q e f u a ∧ NormBelow Q e f b v := by
    rcases d.2.2.1 a b u v ab (inside n u v uv) with inner|outer
    · obtain ⟨ux,xv⟩ := hit n u v uv
      exact False.elim (miss ⟨(test a x).mpr (norm_trans p s.from_contact
          ((test a u).mp inner.1) ((test u x).mp ux)),
        (test x b).mpr (norm_trans p s.from_contact ((test x v).mp xv) ((test v b).mp inner.2))⟩)
    exact ⟨(test u a).mp outer.1,(test b v).mp outer.2⟩
  constructor
  · rcases lub_cases h s fx fa with xa|ax
    · apply False.elim
      apply xa.2
      apply Eq.symm
      apply only
      intro n u v uv
      obtain ⟨ua,bv⟩ := contains (fun k => lub_absurd s xa ((test a x).mp k.1)) n u v uv
      exact ⟨(test u a).mpr ua,(test a v).mpr (norm_trans p s.from_contact weak bv)⟩
    exact (test a x).mpr ax
  rcases lub_cases h s fb fx with bx|xb
  · apply False.elim
    apply bx.2
    apply only
    intro n u v uv
    obtain ⟨ua,bv⟩ := contains (fun k => lub_absurd s bx ((test x b).mp k.2)) n u v uv
    exact ⟨(test u b).mpr (norm_trans p s.from_contact ua weak),(test b v).mpr bv⟩
  exact (test x b).mpr xb

theorem dy_chain_iff (h : rf_law Q e o) (s : Start Q e f o) :
    dy_law Q e o ↔ dy_full Q e o := by
  constructor
  · intro law W path
    obtain ⟨x,hit,only⟩ := law _ (dy_path_chain s path)
    refine ⟨x,fun n a b ab => hit a b ⟨n,ab⟩,?_⟩
    intro y hy
    apply only
    rintro a b ⟨n,ab⟩
    exact hy n a b ab
  intro full D d
  obtain ⟨W,path,inside⟩ := dy_number s d
  obtain ⟨x,hit,only⟩ := full W path
  exact ⟨x,dy_extend h s d path inside hit only,
    fun y hy => only y (fun n a b ab => hy a b (inside n a b ab))⟩

#print axioms dy_path_chain
#print axioms dy_extend
#print axioms dy_chain_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
