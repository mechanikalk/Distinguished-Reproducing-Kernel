import ReturnCorOrder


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

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

/-- Paired quotients on the recovered axes. A denominator must be nonzero
    on both sides. Positivity on the second axis follows from the pairing. -/
def cor_fraction (Q : X → X → Prop) (e f : X) (R : Y → Y → Prop) (E F : Y)
    (T : X → Y → Prop) (x : X) (x' : Y) : Prop :=
  ∃ d d' n n', T d d' ∧ T n n' ∧ SquareValue Q e f d ∧
    (¬ Origin Q d) ∧ (¬ Origin R d') ∧ Times Q e f d x n ∧ Times R E F d' x' n'

theorem cor_frac_embed (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (i : T x x') :
    cor_fraction Q e f R E F T x x' :=
  ⟨e,E,x,x',m.2.1,i,unit_square p,p.unit,q.unit,
    p.unit_left (m.2.2.1 i).1.1,q.unit_left (m.2.2.1 i).2.1⟩

theorem cor_frac_fixed (s : Start Q e f o) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (i : cor_fraction Q e f R E F T x x') :
    Adjoint Q e f x x ∧ Adjoint R E F x' x' := by
  obtain ⟨_,_,_,_,u,v,_,nd,nd',dx,dx'⟩ := i
  exact ⟨nr_fixed_div s.1.spine (cx_ab s) (m.2.2.1 u).1 (m.2.2.1 v).1 nd dx,
    nr_fixed_div t.1.spine (cx_ab t) (m.2.2.1 u).2 (m.2.2.1 v).2 nd' dx'⟩

theorem cor_frac_test (s : Start Q e f o) (sd : SquareValue Q e f d)
    (nd : ¬ Origin Q d) (dx : Times Q e f d x n) :
    SquareValue Q e f x ↔ SquareValue Q e f n :=
  ⟨fun sx => square_product s.1.spine (unit_central (cx_ab s)) sd sx dx,
    square_remove s.1.spine (unit_central (cx_ab s)) sd nd dx⟩

theorem cor_frac_sign (s : Start Q e f o) (t : Start R E F O)
    (m : cor_part Q e f o R E F O T) (i : cor_fraction Q e f R E F T x x') :
    SquareValue Q e f x ↔ SquareValue R E F x' := by
  obtain ⟨_,_,_,_,u,v,sd,nd,nd',dx,dx'⟩ := i
  have sd' := (m.2.2.2.2.2.2 u).mp sd
  exact (cor_frac_test s sd nd dx).trans
    ((m.2.2.2.2.2.2 v).trans (cor_frac_test t sd' nd' dx').symm)

theorem cor_frac_neg (p : Spine Q e f o) (q : Spine R E F O)
    (m : cor_part Q e f o R E F O T) (i : cor_fraction Q e f R E F T x x')
    (xy : Plus Q e f x y o) (xy' : Plus R E F x' y' O) :
    cor_fraction Q e f R E F T y y' := by
  obtain ⟨d,d',_,_,u,v,sd,nd,nd',dx,dx'⟩ := i
  have rd := (m.2.2.1 u).1.1
  have rd' := (m.2.2.1 u).2.1
  obtain ⟨_,dy⟩ := p.product rd ((p.incidence.projective_plus p.moves _ _ _).mpr xy).2.1
  obtain ⟨_,dy'⟩ := q.product rd' ((q.incidence.projective_plus q.moves _ _ _).mpr xy').2.1
  have neg := p.left_dist xy dx dy (p.times_zero_right rd)
  have neg' := q.left_dist xy' dx' dy' (q.times_zero_right rd')
  exact ⟨d,d',_,_,u,m.2.2.2.2.1 v neg neg',sd,nd,nd',dy,dy'⟩

#print axioms cor_fraction
#print axioms cor_frac_embed
#print axioms cor_frac_fixed
#print axioms cor_frac_test
#print axioms cor_frac_sign
#print axioms cor_frac_neg
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

