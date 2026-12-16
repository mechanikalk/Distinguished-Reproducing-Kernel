import SignedLagrange
import SignedDomains

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The normalized determinant calculation uses the four original points
    alone. q is line spread, t is its complementary ratio. -/
def hp_line (Q : X → X → Prop) (e o : X) (sign : Bool)
    (a x b y c u d v q t : X) :=
  ∃ i j k l m n, hp_exterior Q e o sign a x b y a x b y i ∧
    hp_exterior Q e o sign c u d v c u d v j ∧
    hp_exterior Q e o sign a x b y c u d v k ∧
    hp_exterior Q e o sign c u d v a x b y l ∧
    am_mul Q e o i j m ∧ am_mul Q e o k l n ∧ ¬ SameRow Q m o ∧
    hs_div Q e o n m t ∧ IntrinsicSum Q q t e

/-- Polar-line spread is the quadrance between the two poles. -/
theorem hp_line_iff (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s) :
    hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
      hs_read Q e o sign T.1 p Z.1 s q t := by
  constructor
  · rintro ⟨i,j,k,l,m,n,aa,bb,ab,ba,ij,kl,nm,div,sum⟩
    have tz := (hp_lagrange w right left).mp ba
    exact ⟨i,j,l,k,m,n,(hp_norm w left).mp aa,(hp_norm w right).mp bb,tz,
      (hp_lagrange w left right).mp ab,ij,aq_comm w kl (hs_axis w tz),nm,div,sum⟩
  rintro ⟨i,j,k,l,m,n,tt,zz,tz,zt,ij,kl,nm,div,sum⟩
  exact ⟨i,j,l,k,m,n,(hp_norm w left).mpr tt,(hp_norm w right).mpr zz,
    (hp_lagrange w left right).mpr zt,(hp_lagrange w right left).mpr tz,
    ij,aq_comm w kl (hs_axis w zt),nm,div,sum⟩

theorem hp_line_domain (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s) :
    (∃ q t, hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t) ↔
      (¬ hp_exterior Q e o sign A.1 x B.1 y A.1 x B.1 y o) ∧
      (¬ hp_exterior Q e o sign F.1 u G.1 v F.1 u G.1 v o) := by
  have dom := hs_domain w (sign := sign) (x := p) (y := s)
    left.2.2.1.1.1 right.2.2.1.1.1
  constructor
  · rintro ⟨q,t,h⟩
    obtain ⟨nt,nz⟩ := dom.mp ⟨q,t,(hp_line_iff w left right).mp h⟩
    exact ⟨fun a' => nt ((hp_norm w left).mp a'),fun b' => nz ((hp_norm w right).mp b')⟩
  rintro ⟨na,nb⟩
  obtain ⟨q,t,h⟩ := dom.mpr ⟨fun a' => na ((hp_norm w left).mpr a'),
    fun b' => nb ((hp_norm w right).mpr b')⟩
  exact ⟨q,t,(hp_line_iff w left right).mpr h⟩

/-- Eliminate both pole witnesses from the domain test. -/
theorem hp_domain_points (w : rw_marked Q e o f M D P) (sign : Bool)
    (ra : Aligned Q e a) (rb : Aligned Q e b) (rc : Aligned Q e c) (rd : Aligned Q e d)
    (x y u v : X) :
    (∃ q t, hp_line Q e o sign a x b y c u d v q t) ↔
      (¬ hp_exterior Q e o sign a x b y a x b y o) ∧
      (¬ hp_exterior Q e o sign c u d v c u d v o) := by
  obtain ⟨_,_,xa⟩ := hp_resolve w ra x
  obtain ⟨_,_,yb⟩ := hp_resolve w rb y
  obtain ⟨_,_,uc⟩ := hp_resolve w rc u
  obtain ⟨_,_,vd⟩ := hp_resolve w rd v
  obtain ⟨_,_,left⟩ := hp_polar_total w sign xa yb
  obtain ⟨_,_,right⟩ := hp_polar_total w sign uc vd
  exact hp_line_domain w left right

theorem hp_line_laws (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (h : hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t) :
    IntrinsicSum Q q t e ∧ am_star Q e o q q ∧ am_star Q e o t t ∧
      (SameRow Q q e ↔ hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v o) ∧
      ∀ i j, hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v i j → SameRow Q q i ∧ SameRow Q t j := by
  have tz := (hp_line_iff w left right).mp h
  obtain ⟨sum,sq,st,_,unit⟩ := hs_laws w (hs_read_swap w tz)
  exact ⟨sum,sq,st,unit.trans (hp_lagrange w left right).symm,
    fun _ _ g => hs_read_unique w tz ((hp_line_iff w left right).mp g)⟩

/-- This includes independent choices of nonzero volume for the two poles.
    A volume factor acts by its adjoint on the corresponding pole. -/
theorem hp_volume (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (ni : ¬ SameRow Q i o) (nj : ¬ SameRow Q j o)
    (il : am_star Q e o i l) (jm : am_star Q e o j m)
    (lt : am_mul Q e o l T.1 a) (lp : am_mul Q e o l p b)
    (mz : am_mul Q e o m Z.1 c) (ms : am_mul Q e o m s d) :
    hp_line Q e o sign A.1 x B.1 y F.1 u G.1 v q t ↔
      hs_read Q e o sign a b c d q t :=
  (hp_line_iff w left right).trans (hs_projective w
    (fun z' => ni ((aq_star_zero w il).mp z')) (fun z' => nj ((aq_star_zero w jm).mp z'))
    lt lp mz ms)

theorem hp_compact_gram (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    hp_exterior Q e o true A.1 x B.1 y A.1 x B.1 y o ↔ hp_same Q A (o,o,o) ∨
      ∃ k, am_mul Q e o k A.1 B.1 ∧ am_mul Q e o k A.2.1 B.2.1 ∧
        am_mul Q e o k A.2.2 B.2.2 := by
  obtain ⟨T,p,left⟩ := hp_polar_total w true xa yb
  have eq := hp_norm w (r := o) left
  obtain ⟨_,_,tp,_,ab,ct⟩ := left
  exact eq.trans (hp_compact_line w xa.1 yb.1 tp ab ct)

/-- The independent pair (1,1,0), (0,0,1) spans a line with null pole on
    the negative face. The same inputs have a compact reading. -/
theorem hp_boundary_line (w : rw_marked Q e o f M D P) :
    hp_polar Q e o f false (e,e,o) e (o,o,e) f (e,e,o) e ∧
    ¬ hp_same Q (e,e,o) (o,o,o) ∧
    hp_exterior Q e o false e e o f e e o f o ∧
    (¬ ∃ q t, hp_line Q e o false e e o f e e o f q t) ∧
    ∃ q t, hp_line Q e o true e e o f e e o f q t := by
  have g := an_group w
  obtain ⟨n,en,_⟩ := g.inverse e
  have zero := g.reversible.toProbeSum.zero g.origin
  have xa : hp_coords Q e o f (e,e,o) e :=
    ⟨⟨am_unit,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have yb : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  have ab : hp_wedge Q e o (e,e,o) (o,o,e) (e,n,o) :=
    ⟨⟨e,o,am_one_left,am_zero_left,(zero e).1⟩,⟨o,e,am_zero_left,am_one_left,en⟩,
      ⟨o,o,am_one_left,am_one_left,(zero o).1⟩⟩
  have ct : hp_correct Q e o false (e,n,o) (e,e,o) :=
    ⟨n,o,am_star_one,an_self w en,am_star_zero,an_swap w en,(zero o).1⟩
  have left : hp_polar Q e o f false (e,e,o) e (o,o,e) f (e,e,o) e :=
    ⟨xa,yb,xa,(e,n,o),ab,ct⟩
  have hit := (hp_norm w left).mpr (hs_null_unit w).1
  have pos : ¬ hp_exterior Q e o true e e o f e e o f o := by
    intro h
    have dep := (hp_compact_gram w xa yb).mp h
    exact am_one_live w ((hp_dependence w xa.1 yb.1 ab).mpr dep).1
  exact ⟨left,fun z' => am_one_live w z'.1,hit,
    fun h => ((hp_line_domain w left left).mp h).1 hit,
    (hp_domain_points w true am_unit (am_null w) am_unit (am_null w) e f e f).mpr ⟨pos,pos⟩⟩

#print axioms hp_line
#print axioms hp_line_iff
#print axioms hp_line_domain
#print axioms hp_domain_points
#print axioms hp_line_laws
#print axioms hp_volume
#print axioms hp_compact_gram
#print axioms hp_boundary_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
