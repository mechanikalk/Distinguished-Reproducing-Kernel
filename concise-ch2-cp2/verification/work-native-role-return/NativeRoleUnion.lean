import NativeRoleDegrees

/-! Pointwise order of these tables is precisely inclusion of their generating indices. No choice of an index for every cell is needed. -/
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

variable {J I : X → Prop}

theorem union_diagonal (d : DualTests Q e f o) (m : Degrees Q e J)
    (v : Agree K (PowerUnion Q e f o J)) : DiagonalClosed Q K e f o := by
  let R := fun L => ∃ j, J j ∧ Agree L (AtIndex Q e f o j)
  obtain ⟨j,k⟩ := m.1
  apply diagonal_union R ⟨AtIndex Q e f o j,j,k,fun _ _ _ => Iff.rfl⟩
  · rintro L ⟨u,h,a⟩
    exact (survey_index.mpr ⟨d,u,m.2 u h,a⟩).diagonal_closed
  intro x y z
  refine (v x y z).trans ?_
  constructor
  · rintro ⟨u,h,a⟩
    exact ⟨AtIndex Q e f o u,⟨u,h,fun _ _ _ => Iff.rfl⟩,a⟩
  rintro ⟨L,⟨u,h,b⟩,a⟩
  exact ⟨u,h,(b x y z).mp a⟩

theorem diagonal_iff_union :
    DiagonalClosed Q K e f o ↔ DualTests Q e f o ∧
      ∃ J, Degrees Q e J ∧ Agree K (PowerUnion Q e f o J) :=
  ⟨fun g => ⟨g.tests,_,g.degrees,g.classify⟩,fun ⟨d,_,m,v⟩ => union_diagonal d m v⟩

theorem degree_of_union (d : DualTests Q e f o) (m : Degrees Q e J)
    (v : Agree K (PowerUnion Q e f o J)) (j : X) :
    ChosenDegree Q K e f o j ↔ J j := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := (dilation_abelian p a).mp d.2
  obtain ⟨h,two⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (show Radial Q e e from .inl rfl) (.inl rfl)
  constructor
  · rintro ⟨mj,t,hit,r⟩
    obtain ⟨i,q,w⟩ := (v e e t).mp r
    have l := (degree_diagonal p a c two mj t).mp hit
    have k := (degree_diagonal p a c two (m.2 _ q) t).mp w
    exact panel_clock_injective p a two k l ▸ q
  intro q
  exact ((union_diagonal d m v).member (m.2 j q)).mpr
    (fun x y z hit => (v x y z).mpr ⟨j,q,hit⟩)

theorem union_order (d : DualTests Q e f o) (mj : Degrees Q e J) (mi : Degrees Q e I) :
    Subtable (PowerUnion Q e f o J) (PowerUnion Q e f o I) ↔ ∀ j, J j → I j := by
  constructor
  · intro sub j kj
    have r := (degree_of_union d mj (K:=PowerUnion Q e f o J) (fun _ _ _ => Iff.rfl) j).mpr kj
    obtain ⟨u,t,l,k⟩ := r
    exact (degree_of_union d mi (K:=PowerUnion Q e f o I) (fun _ _ _ => Iff.rfl) j).mp
      ⟨u,t,l,sub _ _ _ k⟩
  rintro inc x y z ⟨j,k,h⟩
  exact ⟨j,inc j k,h⟩

theorem union_unique (d : DualTests Q e f o) (mj : Degrees Q e J) (mi : Degrees Q e I)
    (v : Agree K (PowerUnion Q e f o J)) (u : Agree K (PowerUnion Q e f o I)) :
    ∀ j, J j ↔ I j :=
  fun j => (degree_of_union d mj v j).symm.trans (degree_of_union d mi u j)

#print axioms union_diagonal
#print axioms diagonal_iff_union
#print axioms degree_of_union
#print axioms union_order
#print axioms union_unique
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
