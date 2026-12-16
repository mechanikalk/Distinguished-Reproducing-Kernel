import ReturnCorSeed
import ReturnCorFracInverse
import ReturnCorExtension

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


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
/-- Any finite set of these pairs can be realized together. For one pair
    this asks that every partial comparison can be extended to include it. -/
def cor_compatible (Q : X → X → Prop) (e f o : X) (R : Y → Y → Prop) (E F O : Y)
    (a : X) (b : Y) : Prop :=
  ∀ T, cor_part Q e f o R E F O T →
    ∃ W, cor_part Q e f o R E F O W ∧ (∀ {x y}, T x y → W x y) ∧ W a b

theorem cor_reverse (i : cor_compatible Q e f o R E F O a b') :
    cor_compatible R E F O Q e f o b' a := by
  intro T m
  obtain ⟨W,n,l,r⟩ := i _ (cor_flip m)
  exact ⟨_,cor_flip n,fun j => l j,r⟩

/-- Extend successively. Each new witness retains every old comparison,
    so there is no directedness, maximality or choice assumption. -/
theorem cor_together (i : cor_compatible Q e f o R E F O a a')
    (j : cor_compatible Q e f o R E F O b b') (m : cor_part Q e f o R E F O T) :
    ∃ W, cor_part Q e f o R E F O W ∧ (∀ {x y}, T x y → W x y) ∧ W a a' ∧ W b b' := by
  obtain ⟨_,n,f,r⟩ := i T m
  obtain ⟨_,p,g,s⟩ := j _ n
  exact ⟨_,p,fun u => g (f u),g r,s⟩

theorem cor_stable (s : Start Q e f o) (t : Start R E F O) :
    cor_part Q e f o R E F O (cor_compatible Q e f o R E F O) := by
  obtain ⟨_,seed⟩ := cor_seed s t
  refine ⟨fun _ m => ⟨_,m,fun u => u,m.1⟩,fun _ m => ⟨_,m,fun u => u,m.2.1⟩,?_,?_,?_,?_,?_⟩
  · intro _ _ i
    obtain ⟨_,m,_,u⟩ := i _ seed
    exact m.2.2.1 u
  · intro _ _ _ _ _ _ i j a b T p
    obtain ⟨_,m,l,u,v⟩ := cor_together i j p
    exact ⟨_,m,@l,m.2.2.2.1 u v a b⟩
  · intro _ _ _ _ i a b T p
    obtain ⟨_,m,l,u⟩ := i T p
    exact ⟨_,m,@l,m.2.2.2.2.1 u a b⟩
  · intro _ _ _ _ _ _ i j a b T p
    obtain ⟨_,m,l,u,v⟩ := cor_together i j p
    exact ⟨_,m,@l,m.2.2.2.2.2.1 u v a b⟩
  intro _ _ i
  obtain ⟨_,m,_,u⟩ := i _ seed
  exact m.2.2.2.2.2.2 u

theorem cor_inv (s : Start Q e f o) (t : Start R E F O)
    (i : cor_compatible Q e f o R E F O a a')
    (ab : Times Q e f a b e) (cd : Times R E F a' b' E) :
    cor_compatible Q e f o R E F O b b' := by
  intro T p
  obtain ⟨_,m,l,u⟩ := i T p
  obtain ⟨_,n,g,j⟩ := cor_invert s t m u ab cd
  exact ⟨_,n,fun a => g (l a),j⟩

theorem cor_root (h : cor_roots Q e f) (s : Start Q e f o)
    (k : cor_roots R E F) (t : Start R E F O)
    (i : cor_compatible Q e f o R E F O a a')
    (pr : SquareValue Q e f r) (ps : SquareValue R E F r')
    (rr : Times Q e f r r a) (ss : Times R E F r' r' a') :
    cor_compatible Q e f o R E F O r r' := by
  intro T p
  obtain ⟨_,m,l,u⟩ := i T p
  obtain ⟨_,n,g,j⟩ := cor_adjoin h s k t m u pr ps rr ss
  exact ⟨_,n,fun a => g (l a),j⟩

#print axioms cor_compatible
#print axioms cor_reverse
#print axioms cor_together
#print axioms cor_stable
#print axioms cor_inv
#print axioms cor_root
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
