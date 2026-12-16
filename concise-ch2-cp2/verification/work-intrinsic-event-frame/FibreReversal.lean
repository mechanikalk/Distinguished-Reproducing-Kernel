import TurnAdjoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- The entire table acts on each of its slots. When every symmetry
    reversing the arguments sends x to the same y, the direct motions
    fix y. The recovered scalar adjoint is exactly this common image. -/
theorem reversal_iff (r : ReturnsAt K e f o) :
    (∀ D, Corresponds D K K → Crosses K D → ∀ z, D x z → y=z) ↔
    Adjoint (Links K) e f x y := by
  have p := r.spine
  obtain ⟨m,c⟩ := SymmetryTest.mirror_graph r
  constructor
  · intro all
    obtain ⟨z,xz⟩ := m.1.1 x
    obtain rfl := all _ m c z xz
    have ry := SymmetryTest.radial_of_fixed (x:=y) r (by
      intro D g t w yw
      exact all _ (m.chain g) (c.before t) _ ⟨y,xz,yw⟩)
    have b := twin_bridge p ((commute_abelian p).mpr (Release.geometry r).2.2.1)
    have rx := push_radial p b.flip (show Reverse (Twin (Links K) e f) e e from twin_pivot p)
      (show Reverse (Twin (Links K) e f) y x from xz) ry
    obtain ⟨a,xa⟩ := adjoint_exists p rx
    obtain rfl := all _ m c a (adjoint_motion p xa)
    exact xa
  intro xy D g rev z xz
  exact SymmetryTest.fixed_of_radial r xy.1 (m.chain g) (c.chain rev)
    ⟨x,adjoint_motion p (xy.reverse p),xz⟩

/-- No marks occur in the condition on the left. The opposite is
    recognized by a central involution that changes the given row. -/
theorem sign_iff (r : ReturnsAt K e f o) :
    ((∀ D, Corresponds D K K → Crosses K D → ∀ z, D i z → j=z) ∧
      ¬ SameRow (Links K) i j ∧
      ∃ H, CentralMotion K H ∧ SquaresTo K H Eq ∧ H i j) ↔
    Adjoint (Links K) e f i j ∧ Plus (Links K) e f i j o ∧ ¬ Origin (Links K) i := by
  have p := r.spine
  constructor
  · rintro ⟨anti,ne,H,h,sq,ij⟩
    have ad := (reversal_iff r).mp anti
    rcases central_involution r.source h sq with stay|turn
    · exact False.elim (ne (stay ij))
    refine ⟨ad,half_plus p ad.radial (turn ij),?_⟩
    intro z
    obtain rfl := p.pin z
    obtain rfl := adjoint_unique p (adjoint_zero p) ad
    exact ne (fun _ => Iff.rfl)
  rintro ⟨ad,s,ni⟩
  obtain ⟨h,sq,_⟩ := central_opposite r.source
  exact ⟨(reversal_iff r).mpr ad,fun same => RankTest.skew_distinct p ad s ni (p.axis ad.1 same),
    _,h,sq,half_of_sum p s⟩

theorem diagonal_iff (r : ReturnsAt K e f o) (ki : K i i d)
    (ii : Projective.pairing (Links K) e i i w) :
    (∃ b, K b b d ∧ ∀ D, Corresponds D K K → Crosses K D → ∀ z, D b z → b=z) ↔
    ∃ b, Adjoint (Links K) e f b b ∧ Times (Links K) e f b b w := by
  have p := r.spine
  constructor
  · rintro ⟨b,kb,all⟩
    have fb := (reversal_iff r).mp all
    obtain ⟨v,mul⟩ := p.product fb.1 fb.1
    have bb := line_pair p fb.1 fb mul
    have le := norm_refl p (Range.paired_output r ki)
    have vw := norm_antisymm p ((Range.diagonal_order r bb ii kb ki).mp le)
      ((Range.diagonal_order r ii bb ki kb).mp le)
    exact ⟨b,fb,vw ▸ mul⟩
  rintro ⟨b,fb,mul⟩
  exact ⟨b,Range.copy_entry r ki ii (line_pair p fb.1 fb mul),(reversal_iff r).mpr fb⟩

/-- Every diagonal label is itself fixed by every reversal, even when
    the corresponding fibre has no common fixed point. -/
theorem label_fixed (r : ReturnsAt K e f o) (ki : K i i d) :
    ∀ D, Corresponds D K K → Crosses K D → ∀ z, D d z → d=z :=
  (reversal_iff r).mpr (Cycle.flip r ki ki)

#print axioms reversal_iff
#print axioms sign_iff
#print axioms diagonal_iff
#print axioms label_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.ReturnFibre
