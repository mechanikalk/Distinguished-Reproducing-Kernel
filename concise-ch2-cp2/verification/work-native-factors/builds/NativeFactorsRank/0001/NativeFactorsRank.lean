import NativeRechartDual

/-! A vanishing exterior label forces a nonzero probe silent on both columns.
Two independent reference columns therefore admit only active labels. -/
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
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def RankDrop (Q : X → X → Prop) (o x y : X) :=
  ∃ k, ¬ Origin Q k ∧ Same Q k o x ∧ Same Q k o y

theorem RankDrop.swap (h : RankDrop Q o x y) : RankDrop Q o y x := by
  obtain ⟨k,n,l,r⟩ := h
  exact ⟨k,n,r,l⟩

theorem rank_scale (p : Spine Q e f o) (h : Origin Q z → RankDrop Q o x y)
    (g : PointScale Q e o a x u) (v : PointScale Q e o a z t) (zero : Origin Q t) :
    RankDrop Q o u y := by
  rcases g with ⟨_,rfl⟩|⟨_,m,mo,ma,mx⟩
  · obtain ⟨k,n,s⟩ := p.perp y
    exact ⟨k,n,ident,s⟩
  have pin {x : X} {N : X → X → Prop} (n : Generation.Parallel Q N)
      (no : N o o) (nx : N x o) : Origin Q x := by
    intro k hit
    have active : ¬ Origin Q k := fun q => q _ (p.symmetric hit)
    exact p.origin k (((n.compare active no nx).mpr ident k (.inl rfl)).mpr hit)
  have oz : Origin Q z := by
    rcases v with ⟨rfl,_⟩|⟨_,n,no,_,nz⟩
    · exact (p.unit (pin m mo ma)).elim
    exact pin n no (p.pin zero ▸ nz)
  obtain ⟨k,n,l,r⟩ := h oz
  exact ⟨k,n,(m.compare n mo mx).mp l,r⟩

theorem rank_shear (h : RankDrop Q o x y) (g : PointShear Q e o x y u) :
    RankDrop Q o u y := by
  obtain ⟨k,n,l,r⟩ := h
  obtain ⟨_,w,sc,_,_,_,m,mo,mw⟩ := g
  have sw : Same Q k o w := by
    rcases sc with ⟨_,rfl⟩|⟨_,d,do',_,dy⟩
    · exact ident
    exact (d.compare n do' dy).mp r
  exact ⟨k,n,link l (m.keep n sw mo mw),r⟩

theorem exterior_rank (p : Spine Q e f o) (g : Exterior Q e f o x y z) (zero : Origin Q z) :
    RankDrop Q o x y := by
  refine g (fun u v a => Origin Q a → RankDrop Q o u v)
    ⟨fun bad => (p.unit bad).elim,fun h => rank_scale p h,?_,
      fun h s j => rank_shear (h j) s,?_⟩ zero
  · exact fun h s t j => (rank_scale p (fun w => (h w).swap) s t j).swap
  exact fun h s j => (rank_shear (h j).swap s).swap

theorem seed_live (p : Spine Q e f o) (g : GeneratedPair Q e f e f z) : ¬ Origin Q z := by
  intro zero
  obtain ⟨k,n,l,r⟩ := exterior_rank p ((exterior_iff p _ _ _).mpr g) zero
  have le := p.reciprocal_probe n p.unit l
  have lf := p.reciprocal_probe n p.upright r
  exact n (fun t h => p.origin t ((p.separate le lf t).mpr h))

#print axioms RankDrop
#print axioms RankDrop.swap
#print axioms rank_scale
#print axioms rank_shear
#print axioms exterior_rank
#print axioms seed_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
