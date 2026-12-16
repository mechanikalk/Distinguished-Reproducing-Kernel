import ReturnHalfDouble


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

/-- Every chain contains an interval whose reciprocal width is a
    unit mark at least as large as any specified mark. -/
theorem hr_span (s : Start Q e f o) (chain : dy_chain Q e o D)
    (mk : Projective.Mark Q e i) :
    ∃ a b w m, D a b ∧ Plus Q e f a w b ∧ Times Q e f w m e ∧
      Projective.Mark Q e m ∧ NormBelow Q e f e m ∧ NormBelow Q e f i m := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have re := (adjoint_unit p).1
  refine mk.induction (fun t => ∃ a b w m, D a b ∧ Plus Q e f a w b ∧ Times Q e f w m e ∧
      Projective.Mark Q e m ∧ NormBelow Q e f e m ∧ NormBelow Q e f t m) ?_ ?_
  · intro z hz
    have ez := p.pin hz
    subst z
    exact ⟨o,e,e,e,chain.1,g.commute p.origin (g.plus_zero re p.origin),
      p.unit_left re,hr_unit s,norm_refl p re,lub_le s (lub_unit_positive s)⟩
  rintro x y mx ⟨a,b,w,m,ab,aw,wm,mm,em,xm⟩ step
  obtain ⟨u,v,uv,half⟩ := chain.2.2.2 a b ab
  obtain ⟨d,ud,dd⟩ := hr_half s half aw
  obtain ⟨j,mj,add,dj⟩ := hr_double s dd mm wm
  have e0 := g.commute p.origin (g.plus_zero re p.origin)
  have om := norm_trans p s.from_contact (lub_le s (lub_unit_positive s)) em
  have fm := mark_fixed p mm
  exact ⟨u,v,d,j,uv,ud,dj,mj,
    (lim_plus s (adjoint_zero p) fm e0 add om).1 em,
    (lim_plus s (mark_fixed p mx) fm
      ((p.incidence.projective_plus p.moves _ _ _).mp step) add xm).1 em⟩

theorem hr_gap_pos (s : Start Q e f o) (lt : NormLess Q e x y)
    (xd : Plus Q e f x d y) : NormLess Q e o d := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  obtain ⟨_,sd,ad⟩ := lub_le s lt
  obtain rfl := g.cancel p.origin ad xd
  exact lub_lt s (lub_nonneg s sd) (fun eq => (norm_strict p xd).mp lt.2 (eq ▸ p.origin))

/-- If two points survive one interval, their gap is at most its width. -/
theorem hr_gap_le (s : Start Q e f o) (ix : dy_in Q e a b x) (iy : dy_in Q e a b y)
    (xd : Plus Q e f x d y) (aw : Plus Q e f a w b) : NormBelow Q e f d w := by
  have p := s.1.spine
  have g := Seed.moves p.incidence p.moves
  have test := norm_test p s.from_contact
  have add := p.incidence.projective_plus p.moves
  obtain ⟨_,ad⟩ := g.sum_exists p.origin (add _ _ _ |>.mpr aw).1 (add _ _ _ |>.mpr xd).2.1
  apply (norm_add_iff p ad aw).mp
  exact norm_trans p s.from_contact
    ((norm_add_iff p (g.commute p.origin ad) (g.commute p.origin xd)).mpr ((test _ _).mp ix.1))
    ((test _ _).mp iy.2)

#print axioms hr_span
#print axioms hr_gap_pos
#print axioms hr_gap_le
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
