import OrbitRiseRows

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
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


open ReversalAxis Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- Test a skew exchange on all pairs. The reverse only needs its
    action at the unit and a single exchanged unit. No norm is imposed. -/
theorem skew_test (r : ReturnsAt K e f o) (i : X) :
    let Q := Links K
    let A := TurnExchange Q e f i
    (∃ j, Adjoint Q e f i j ∧ Plus Q e f i j o) ↔
      (∀ x, ∃ y, A x y) ∧
      ∀ a b c d u v, A a b → A c d →
        Projective.pairing Q e b c u → Projective.pairing Q e a d v → Plus Q e f u v o := by
  intro Q A
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  constructor
  · rintro ⟨j,adj,zero⟩
    refine ⟨turn_total p adj.radial,?_⟩
    rintro a b c d u v ⟨w,hu,su⟩ cd bc ad
    obtain ⟨z,hz⟩ := exchange_total p d
    exact Cycle.scalar_skew p ab adj zero su ((slide p hz).mp cd) bc ((exchange_pair p hu hz v).mp ad)
  rintro ⟨total,skew⟩
  obtain ⟨_,_,_,si⟩ := total e
  have ri := si.1
  obtain ⟨j,ij⟩ := adjoint_exists p ri
  obtain ⟨_,m,me⟩ := p.moves.dilations i ri
  have ex : ProjectiveScale Q e i e i := ⟨ri,_,i,m,me,me,fun _ => Iff.rfl⟩
  obtain ⟨w,h⟩ := exchange_total p e
  obtain ⟨q,k⟩ := exchange_total p i
  have wi : A w i := ⟨e,exchange_reverse h,ex⟩
  have eq : A e q := (slide p (exchange_reverse k)).mpr ex
  have ey := line_pair p (.inl rfl) ij (p.unit_left ij.1)
  exact ⟨j,ij,skew w i e q i j wi eq (p.unit_pair ri) ((exchange_pair p h k j).mp ey)⟩

/-- A finite-orbit obstruction is equivalent to failure of a nonzero
    skew exchange. The exchange at the unit is always self-adjoint. -/
theorem pair_iff (r : ReturnsAt K e f o) :
    let Q := Links K
    let T := TurnExchange Q e f
    (∀ S : X → Prop, Release.Batch S → ∃ M x, Corresponds M K K ∧ Transport K M ∧
       M f x ∧ ∀ w, S w → ¬ SameRow Q x w) ↔
    (∀ a, ∃ b, T e a b) ∧
    (∀ a b c d u, T e a b → T e c d →
      (Projective.pairing Q e b c u ↔ Projective.pairing Q e a d u)) ∧
    ∃ i, ¬ Origin Q i ∧ (∀ a, ∃ b, T i a b) ∧
      ∀ a b c d u v, T i a b → T i c d →
        Projective.pairing Q e b c u → Projective.pairing Q e a d v → Plus Q e f u v o := by
  intro Q T
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  apply (grows_iff r).trans
  constructor
  · rintro ⟨x,y,xy,ne⟩
    obtain ⟨_,i,j,_,ij,s,ni,_⟩ := RankTest.direction_of_pair p xy ne
    obtain ⟨all,_,test⟩ := (turn_adjoint p ab e e).mp (adjoint_unit p)
    exact ⟨all,test,i,ni,(skew_test r i).mp ⟨j,ij,s⟩⟩
  rintro ⟨_,_,i,ni,h⟩
  obtain ⟨j,ij,s⟩ := (skew_test r i).mpr h
  exact ⟨i,j,ij,fun eq => ni (p.double_zero ⟨o,p.origin,eq.symm ▸ s⟩)⟩

/-- The square acts by the negative norm. For this particular skew
    direction a single fixed root is necessary and sufficient for some
    normalized quarter-turn on the very same comparison table. -/
theorem one_norm (r : ReturnsAt K e f o) (ni : ¬ Origin (Links K) i)
    (h : ∀ a, ∃ b, TurnExchange (Links K) e f i a b)
    (sk : ∀ a b c d u v, TurnExchange (Links K) e f i a b → TurnExchange (Links K) e f i c d →
      Projective.pairing (Links K) e b c u → Projective.pairing (Links K) e a d v →
      Plus (Links K) e f u v o) :
    let Q := Links K
    let T := TurnExchange Q e f
    ∃ d k, Projective.pairing Q e i i d ∧ ¬ Origin Q d ∧ Plus Q e f k d o ∧
      (∀ a c, (∃ b, T i a b ∧ T i b c) ↔ ProjectiveScale Q e k a c) ∧
      ((∃ t, Adjoint Q e f t t ∧ Times Q e f t t d) ↔
        ∃ u v, Cycle.OrthogonalOutputs K u v) := by
  intro Q T
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  obtain ⟨j,ij,s⟩ := (skew_test r i).mpr ⟨h,sk⟩
  obtain ⟨d,prod⟩ := p.product ij.radial ij.1
  obtain ⟨k,sq⟩ := p.product ij.radial ij.radial
  refine ⟨d,k,line_pair p ij.radial ij prod,p.product_nonzero ni (ij.live p ni) prod,
    p.left_dist s sq prod (p.times_zero_right ij.radial),turn_mul r sq,?_⟩
  apply (RankTest.normalizable p ab ij s ni prod).symm.trans
  constructor
  · rintro ⟨u,v,phase⟩
    exact ⟨u,v,(Cycle.output_iff r).mpr phase⟩
  rintro ⟨u,v,phase⟩
  exact ⟨u,v,(Cycle.output_iff r).mp phase⟩

#print axioms skew_test
#print axioms pair_iff
#print axioms one_norm
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
