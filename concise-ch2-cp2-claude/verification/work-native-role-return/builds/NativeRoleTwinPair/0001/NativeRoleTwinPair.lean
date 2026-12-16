import NativeRoleTwinProbes

/-! Two inputs and three common probe hits suffice. The reversed points may be supplied independently for every pair. -/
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


variable {M N D : X → X → Prop}

def PairReversal (Q : X → X → Prop) (e : X) :=
  ∀ x y, Radial Q e x → ¬ Origin Q x → Radial Q e y → ¬ Origin Q y →
    ∃ u v, Radial Q e u ∧ Radial Q e v ∧
      CommonHit Q e x u e ∧ CommonHit Q e y v e ∧ CommonHit Q y x u v

theorem pair_reversal_order (p : Spine Q e f o) (g : PairReversal Q e) : Abelian Q e f := by
  intro x y z xy
  obtain ⟨rx,ry⟩ := product_axes xy
  rcases p.split rx with hx|nx
  · obtain rfl := p.pin hx
    exact p.incidence.rays.single (p.times_zero_left ry) xy ▸ p.times_zero_right ry
  rcases p.split ry with hy|ny
  · obtain rfl := p.pin hy
    exact p.incidence.rays.single (p.times_zero_right rx) xy ▸ p.times_zero_left rx
  obtain ⟨u,ax⟩ := adjoint_exists p rx
  obtain ⟨_,_,ra,rb,first,second,pair⟩ := g u y ax.1 (ax.live p nx) ry ny
  have au := (probe_adjoint_iff p ax.1 ra).mp (common_probes p first)
  obtain rfl := adjoint_unique p au (ax.reverse p)
  have ay := (probe_adjoint_iff p ry rb).mp (common_probes p second)
  obtain ⟨_,yx⟩ := p.product ry rx
  have eq := (probe_equal p (line_pair p ry au yx)
    (line_pair p rx (ay.reverse p) xy)).mp (common_probes p pair)
  exact eq ▸ yx

theorem common_live (p : Spine Q e f o) (a : Anchor Q e)
    (r : Projective.pairing Q e x y z) (nz : ¬ Origin Q z) (s : SameProbes Q x y u v) :
    CommonHit Q x y u v := by
  apply (probe_cases p a s).resolve_right
  rintro ⟨none,_⟩
  apply nz
  intro b hit
  obtain ⟨_,rt,k⟩ := p.read b
  have h := (k _ r.1).mpr (p.symmetric hit)
  obtain ⟨_,d,de⟩ := p.moves.dilations _ rt
  exact none _ d ((probe_at r d de).mpr (p.symmetric h))

theorem pair_reversal_iff (p : Spine Q e f o) (a : Anchor Q e) :
    PairReversal Q e ↔ UnitReversal Q e := by
  apply Iff.trans _ (unit_reversal_iff p).symm
  refine ⟨pair_reversal_order p,?_⟩
  intro c x y rx nx ry ny
  obtain ⟨_,tx,s⟩ := triple_twin p a ⟨rx,nx⟩
  obtain ⟨_,ty,t⟩ := triple_twin p a ⟨ry,ny⟩
  have ax := tx.axis p rx
  obtain ⟨_,mul⟩ := p.product ry ax.1
  have pair := line_pair p ry ax mul
  exact ⟨_,_,ax.1,(ty.axis p ry).1,s,t,
    common_live p a pair (p.product_nonzero ny (ax.live p nx) mul)
      ((probe_equal p pair (twin_pair_flip p c ty tx pair)).mpr rfl)⟩

theorem pair_reversal_global (p : Spine Q e f o) (a : Anchor Q e) :
    PairReversal Q e ↔ ∃ D, Bridge Q Q D ∧ D e e ∧ D f f ∧
      ∀ x y u v, D x u → D y v → SameProbes Q x y v u := by
  refine ⟨fun g => ?_,?_⟩
  · have c : Abelian Q e f := pair_reversal_order p g
    obtain ⟨d,de,df,_⟩ := twin_unit_probes p c
    refine ⟨_,d,de,df,?_⟩
    intro x y u v dx dy
    obtain ⟨_,_,k,_⟩ := pair_value p x y
    exact (probe_equal p k (twin_pair_flip p c dx dy k)).mpr rfl
  rintro ⟨D,d,de,_,h⟩
  exact (pair_reversal_iff p a).mpr ⟨D,d,de,fun x y _ dx => h e x e y de dx⟩

#print axioms PairReversal
#print axioms pair_reversal_order
#print axioms common_live
#print axioms pair_reversal_iff
#print axioms pair_reversal_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
