import NativeTriangleNormInverse

/-! The coordinate formula selects the genuine two-sided inverse precisely
away from zero. Its denominator is also the ordered adjoint norm. -/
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


theorem Cartesian.inverse (p : Spine Q e f o) (c : Abelian Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b)
    (k : CartesianNorm Q e f a b n) (nx : ¬ Origin Q x) :
    ∃ y u v, Cartesian Q e f i y u v ∧ CartesianInverse Q e f a b n u v ∧
      Inverse Q e f x y ∧ Inverse Q e f y x ∧
      ∀ z, Inverse Q e f x z ∨ Inverse Q e f z x → z=y :=
  ax.inverse_central p (fun _ _ _ h => c h) q k nx

theorem Cartesian.norm_origin (p : Spine Q e f o) (m : NormsCentral Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b)
    (k : CartesianNorm Q e f a b n) : n=o ↔ x=o := by
  obtain ⟨_,adj,xz⟩ := ax.norm_central p m q k
  constructor
  · intro hn
    rcases p.split ax.radial with hx|nx
    · exact p.pin hx
    exact (p.product_nonzero nx (adj.live p nx) xz (hn.symm ▸ p.origin)).elim
  rintro rfl
  exact p.incidence.rays.single xz (p.times_zero_left adj.1)

theorem Cartesian.inverse_iff (p : Spine Q e f o) (m : NormsCentral Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b)
    (k : CartesianNorm Q e f a b n) :
    Inverse Q e f x y ↔ n≠o ∧ ∃ u v, Cartesian Q e f i y u v ∧ CartesianInverse Q e f a b n u v := by
  rcases p.split ax.radial with hx|nx
  · obtain rfl := p.pin hx
    have zero := (ax.norm_origin p m q k).mpr rfl
    exact ⟨fun inv => (p.unit ((p.incidence.rays.single
      (p.times_zero_left (product_axes inv).2) inv) ▸ p.origin)).elim,
      fun w => (w.1 zero).elim⟩
  have nz : n≠o := fun eq => nx (((ax.norm_origin p m q k).mp eq).symm ▸ p.origin)
  obtain ⟨_,_,_,d,inv,xy,_,unique⟩ := ax.inverse_central p m q k nx
  constructor
  · intro g
    exact ⟨nz,_,_,(unique _ (.inl g)).symm ▸ d,inv⟩
  rintro ⟨_,_,_,d',inv'⟩
  obtain ⟨rfl,rfl⟩ := inv.single p (fun hn => nz (p.pin hn)) inv'
  exact d.single p d' ▸ xy

theorem Cartesian.norm_laws (p : Spine Q e f o) (m : NormsCentral Q e f)
    (q : AxialPhase Q e f o i) (ax : Cartesian Q e f i x a b) :
    ∃ n z, CartesianNorm Q e f a b n ∧ Adjoint Q e f x z ∧ Times Q e f x z n ∧
      (n=o ↔ a=o ∧ b=o) ∧ (n=o ↔ x=o) ∧
      (∀ y, Inverse Q e f x y ↔ n≠o ∧
        ∃ u v, Cartesian Q e f i y u v ∧ CartesianInverse Q e f a b n u v) ∧
      (¬ Origin Q x → ∃ y u v, Cartesian Q e f i y u v ∧ CartesianInverse Q e f a b n u v ∧
        Inverse Q e f x y ∧ Inverse Q e f y x ∧
        ∀ w, Inverse Q e f x w ∨ Inverse Q e f w x → w=y) := by
  obtain ⟨_,_,k,_⟩ := ax.norm_value p
  obtain ⟨_,adj,prod⟩ := ax.norm_central p m q k
  exact ⟨_,_,k,adj,prod,ax.norm_zero p k,ax.norm_origin p m q k,
    fun _ => ax.inverse_iff p m q k,ax.inverse_central p m q k⟩

#print axioms Cartesian.inverse
#print axioms Cartesian.norm_origin
#print axioms Cartesian.inverse_iff
#print axioms Cartesian.norm_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
