import NativeRoleBook

/-! Column moves specified by point correspondences alone. No scalar witness or sum graph occurs in the rule. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}


variable {M N D : X → X → Prop} {h : X} {B W : X → Prop} {A : X → X → X → X → Prop}
variable {G F H : (X → X → Prop) → Prop}

def PencilColumn (Q : X → X → Prop) (o x y u : X) :=
  ∃ w, (w=o ∨ ∃ M, Generation.Parallel Q M ∧ M o o ∧ M y w) ∧ PointShift Q o x w u

def PencilStable (Q : X → X → Prop) (o : X) (S : X → X → Prop) :=
  (∀ x y u, PencilColumn Q o x y u → S x y → S u y) ∧
  (∀ x y v, PencilColumn Q o y x v → S x y → S x v) ∧ ∀ x y, S x x → S y y

def PencilPath (Q : X → X → Prop) (o x y u v : X) :=
  ∀ S, PencilStable Q o S → S x y → S u v

theorem pencil_column (p : Spine Q e f o) (x y u : X) :
    PencilColumn Q o x y u ↔ AlongColumn Q e x y u := by
  constructor
  · rintro ⟨w,h,r⟩
    have step := (point_shift p x w u).mp r
    rcases h with rfl|⟨M,m,l,k⟩
    · exact ⟨_,_,(point_scale p _ _ _).mp (.inl ⟨rfl,rfl⟩),step⟩
    obtain ⟨a,j⟩ := m.total e
    exact ⟨a,w,(point_scale p a y w).mp (.inr ⟨M,m,l,j,k⟩),step⟩
  rintro ⟨a,w,t,r⟩
  refine ⟨w,?_,(point_shift p x w u).mpr r⟩
  rcases (point_scale p a y w).mpr t with ⟨_,h⟩|⟨M,m,l,_,k⟩
  · exact .inl h
  exact .inr ⟨M,m,l,k⟩

theorem pencil_stable (p : Spine Q e f o) (S : X → X → Prop) :
    PencilStable Q o S ↔ ShearTest Q e S :=
  ⟨fun h => ⟨fun r => h.1 _ _ _ ((pencil_column p _ _ _).mpr r),
    fun r => h.2.1 _ _ _ ((pencil_column p _ _ _).mpr r),h.2.2 _ _⟩,
   fun h => ⟨fun _ _ _ r => h.left ((pencil_column p _ _ _).mp r),
    fun _ _ _ r => h.right ((pencil_column p _ _ _).mp r),fun _ _ => h.flat⟩⟩

theorem pencil_path (p : Spine Q e f o) (x y u v : X) :
    PencilPath Q o x y u v ↔ ShearPath Q e x y u v :=
  ⟨fun g S h => g S ((pencil_stable p S).mpr h),fun g S h => g S ((pencil_stable p S).mp h)⟩

#print axioms PencilColumn
#print axioms PencilStable
#print axioms PencilPath
#print axioms pencil_column
#print axioms pencil_stable
#print axioms pencil_path
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
