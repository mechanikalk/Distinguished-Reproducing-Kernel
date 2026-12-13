import NativeProjectiveBalanceSpread

/-! A pencil detects its pairing value at every nonorigin pole. All pairings against the origin vanish even when the two rows differ. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
open Seed Direction Generation
open NativeIncidencePlane (Origin Radial Grid Same Corner Plus Times Opposite Conjugate AddPoint)
open PencilMoves (zero_axis product_axis)
variable {X : Type} {Q : X → X → Prop}
variable {e f o x y z w a b c d r s u v l t j k : X}

variable (p : Spine Q e f o)
include p

theorem pencil_iff (g : Projective.pairing Q e x y a) (j : Projective.pairing Q e u y b) :
    (Origin Q y ∨ Same Q y x u) ↔ a=b := by
  constructor
  · rintro (hy|same)
    · obtain rfl := p.pin hy
      exact (pair_unique p g (pair_origin p x)).trans (pair_unique p j (pair_origin p u)).symm
    · apply (probe_equal p g j).mp
      exact fun _ d => exists_congr fun t =>
        ⟨fun ⟨w,h⟩ => ⟨w,(same t (d.ray w)).mp h⟩,
          fun ⟨w,h⟩ => ⟨w,(same t (d.ray w)).mpr h⟩⟩
  · rintro rfl
    obtain ⟨_,_,m,w,r⟩ := p.orbits.transitive y
    rcases p.split r with z|n
    · exact .inl ((m.origin w).mpr z)
    right
    intro t rt
    obtain ⟨s,d⟩ := radial_scale p (fun hy => n ((m.origin w).mp hy)) rt
    exact (g.2 s t d).symm.trans (j.2 s t d)

theorem other_iff (g : Projective.pairing Q e x y a) (j : Projective.pairing Q e x v b) :
    (Origin Q x ∨ Same Q x y v) ↔ a=b := by
  obtain ⟨_,_,yx,_⟩ := pair_value p y x
  obtain ⟨_,_,vx,_⟩ := pair_value p v x
  apply (pencil_iff p yx vx).trans
  constructor
  · rintro rfl
    exact adjoint_unique p (pair_hermitian p yx g) (pair_hermitian p vx j)
  · rintro rfl
    exact adjoint_unique p (pair_hermitian p g yx) (pair_hermitian p j vx)

theorem pencil_live (ny : ¬ Origin Q y) (g : Projective.pairing Q e x y a)
    (j : Projective.pairing Q e u y b) : Same Q y x u ↔ a=b :=
  ⟨fun h => (pencil_iff p g j).mp (.inr h),fun eq => ((pencil_iff p g j).mpr eq).resolve_left ny⟩

theorem other_live (nx : ¬ Origin Q x) (g : Projective.pairing Q e x y a)
    (j : Projective.pairing Q e x v b) : Same Q x y v ↔ a=b :=
  ⟨fun h => (other_iff p g j).mp (.inr h),fun eq => ((other_iff p g j).mpr eq).resolve_left nx⟩

#print axioms pencil_iff
#print axioms other_iff
#print axioms pencil_live
#print axioms other_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance
