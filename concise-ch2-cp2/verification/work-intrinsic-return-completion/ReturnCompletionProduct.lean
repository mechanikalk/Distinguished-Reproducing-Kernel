import ReturnCompletionTotal
import ReturnCompletionAdd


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

/-- Polarization on the matched cuts recovers the product. -/
theorem lub_product (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (cover : ∀ x, Adjoint Q e f x x → ∃ I, lub_match Q e f R E F T x I)
    (xi : lub_match Q e f R E F T x I) (yj : lub_match Q e f R E F T y J)
    (zh : lub_match Q e f R E F T z z') (prod : Times Q e f x y z) : Times R E F I J z' := by
  have addmap : ir_carry (lub_match Q e f R E F T) (Plus Q e f) (Plus R E F) := lub_add h s k t p q m
  have p₁ := s.1.spine
  have q₁ := t.1.spine
  have g := Seed.moves p₁.incidence p₁.moves
  have ab : Abelian Q e f := (commute_abelian p₁).mp s.2.1
  have cd : Abelian R E F := (commute_abelian q₁).mp t.2.1
  have ax := xi.1
  have ay := yj.1
  have az := zh.1
  obtain ⟨a,xx⟩ := p₁.product ax.1 ax.1
  obtain ⟨b,yy⟩ := p₁.product ay.1 ay.1
  obtain ⟨u,xy⟩ := g.sum_exists p₁.origin ax.1 ay.1
  obtain ⟨c,kk⟩ := p₁.product xy.1 xy.1
  obtain ⟨d,add⟩ := g.sum_exists p₁.origin (product_axis xx) (product_axis yy)
  obtain ⟨l,zz⟩ := g.sum_exists p₁.origin az.1 az.1
  have dl := cx_hua_polar p₁ ab xx yy xy kk prod add zz
  have aa := ax.product p₁ ax xx xx
  have bb := ay.product p₁ ay yy yy
  have ak := ax.add p₁ ay xy xy
  obtain ⟨_,ta⟩ := cover a aa
  obtain ⟨_,tb⟩ := cover b bb
  obtain ⟨_,tk⟩ := cover u ak
  obtain ⟨_,tc⟩ := cover c (ak.product p₁ ak kk kk)
  obtain ⟨_,td⟩ := cover d (aa.add p₁ bb add add)
  obtain ⟨_,tl⟩ := cover l (az.add p₁ az zz zz)
  exact cx_hua_polar_back q₁ cd (lub_square h s k t p q m xi ta xx) (lub_square h s k t p q m yj tb yy)
    ((addmap xi yj tk).mp xy) (lub_square h s k t p q m tk tc kk)
    ((addmap ta tb td).mp add) ((addmap zh zh tl).mp zz)
    ((addmap td tl tc).mp dl)

theorem lub_fixed (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (p : lub_dense Q e f o) (q : lub_dense R E F O)
    (m : ge_match Q e f o R E F O T)
    (cover : ∀ x, Adjoint Q e f x x → ∃ I, lub_match Q e f R E F T x I)
    (onto : ∀ I, Adjoint R E F I I → ∃ x, lub_match Q e f R E F T x I) :
    cx_fixed Q e f R E F (lub_match Q e f R E F T) := by
  refine ⟨fun a => ⟨a.1,a.2.1⟩,cover,onto,lub_add h s k t p q m,?_⟩
  intro x y z i j l xi yj zl
  have rev : ∀ a, Adjoint R E F a a → ∃ x, lub_match R E F Q e f (Reverse T) a x := by
    intro a b
    obtain ⟨_,xa⟩ := onto a b
    exact ⟨_,lub_flip xa⟩
  exact ⟨lub_product h s k t p q m cover xi yj zl,
    lub_product k t h s q p (cx_reverse m) rev (lub_flip xi) (lub_flip yj) (lub_flip zl)⟩

theorem lub_full (h : rf_law Q e o) (s : Start Q e f o)
    (k : rf_law R E O) (t : Start R E F O)
    (m : ge_match Q e f o R E F O T)
    (c : lub_decided Q e f o) (d : lub_decided R E F O) :
    cx_fixed Q e f R E F (lub_match Q e f R E F T) := by
  have p : lub_dense Q e f o := lub_decided_dense h s c
  have q : lub_dense R E F O := lub_decided_dense k t d
  refine lub_fixed h s k t p q m (lub_image h s k t p q m d) ?_
  intro y ay
  obtain ⟨x,w⟩ := lub_image k t h s q p (cx_reverse m) c y ay
  exact ⟨x,lub_flip w⟩

#print axioms lub_product
#print axioms lub_fixed
#print axioms lub_full
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
