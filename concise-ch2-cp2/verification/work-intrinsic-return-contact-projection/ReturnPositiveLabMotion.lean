import ReturnReadingFrame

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

/-- Paired motions carry positive comparisons forward. No reverse
implication about comparisons is required. -/
def pmv_pair (Q H J : X → X → Prop) :=
  LineMotion Q H ∧ LineMotion Q J ∧
  ∀ {x y u v}, H x u → J y v → Q x y → Q u v

theorem pmv_of (p : sc_pair Q H J) : pmv_pair Q H J :=
  ⟨p.1,p.2.1,fun a b => (p.2.2 a b).mp⟩

theorem pmv_swap (sym : ∀ x y, Q x y → Q y x) (m : pmv_pair Q M N) : pmv_pair Q N M :=
  ⟨m.2.1,m.1,fun a b h => sym _ _ (m.2.2 b a (sym _ _ h))⟩

theorem pmv_join (m : pmv_pair Q M N) (n : pmv_pair Q U V) :
    pmv_pair Q (Chain M U) (Chain N V) := by
  have move {C D : X → X → Prop} (c : LineMotion Q C) (d : LineMotion Q D) :
      LineMotion Q (Chain C D) := by
    refine ⟨?_,?_,fun ⟨_,l,r⟩ k => (c.2.2 l k).trans (d.2.2 r k)⟩
    · intro x
      obtain ⟨y,l⟩ := c.1 x
      obtain ⟨z,r⟩ := d.1 y
      exact ⟨z,y,l,r⟩
    intro z
    obtain ⟨y,r⟩ := d.2.1 z
    obtain ⟨x,l⟩ := c.2.1 y
    exact ⟨x,y,l,r⟩
  exact ⟨move m.1 n.1,move m.2.1 n.2.1,
    fun ⟨_,a,b⟩ ⟨_,c,d⟩ xy => n.2.2 b d (m.2.2 a c xy)⟩

/-- An image can be replaced by any representative of its row. -/
theorem pmv_replace (p : pmv_pair Q U V) (ea : U e a) (r : SameRow Q a b) :
    ∃ H J, pmv_pair Q H J ∧ H e b := by
  let L := fun x z => ∃ y, U x y ∧ SameRow Q y z
  have inc {x y} (xy : U x y) : L x y := ⟨y,xy,fun _ => Iff.rfl⟩
  refine ⟨L,V,⟨⟨fun x => (p.1.1 x).imp (fun _ => inc),
    fun y => (p.1.2.1 y).imp (fun _ => inc),?_⟩,p.2.1,?_⟩,a,ea,r⟩
  · rintro x z ⟨y,xy,s⟩ k
    exact (p.1.2.2 xy k).trans (fc_aligned s)
  rintro x y u v ⟨_,h,s⟩ k xy
  exact (s v).mp (p.2.2 h k xy)

theorem pmv_cover (axes : ∀ a, Radial Q e a → a=o ∨ ∃ H J, pmv_pair Q H J ∧ H e a)
    (al : Aligned Q e x) : SameRow Q o x ∨ ∃ H J, pmv_pair Q H J ∧ H e x := by
  obtain ⟨a,r,row⟩ := al
  rcases axes _ r with eq|⟨H,J,p,ea⟩
  · subst a
    exact .inl row
  exact .inr (pmv_replace p ea row)

/-- Sharing one positive comparison with a fixed row fixes the
other component at that comparison. -/
theorem pmv_next (sym : ∀ x y, Q x y → Q y x) (m : pmv_pair Q M N)
    (xu : M x u) (r : SameRow Q x u) (yv : N y v) (xy : Q x y) :
    SameRow Q y v :=
  ge_touch (m.2.1.aligned yv) (sym _ _ xy) (sym _ _ ((r v).mpr (m.2.2 xu yv xy)))

theorem pmv_spread (sym : ∀ x y, Q x y → Q y x) (m : pmv_pair Q M N) (yv : M y v) :
    SameRow Q y v ∨ ∀ x u, M x u → SameRow Q x u → Radial Q x y := by
  obtain ⟨a,ra,row⟩ := m.1.aligned yv
  rcases ra with eq|miss
  · subst a
    exact .inl row
  right
  intro x u xu r
  right
  rintro ⟨t,xt,yt⟩
  obtain ⟨w,tw⟩ := m.2.1.1 t
  have same := pmv_next sym (pmv_swap sym m) tw (pmv_next sym m xu r tw xt) yv (sym _ _ yt)
  exact miss ⟨t,yt,(row t).mpr ((same t).mp yt)⟩


#print axioms pmv_pair
#print axioms pmv_of
#print axioms pmv_swap
#print axioms pmv_join
#print axioms pmv_replace
#print axioms pmv_cover
#print axioms pmv_next
#print axioms pmv_spread
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
