import ReturnEntryOverlap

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
/-- This implication uses no model assumptions. The old test on
simultaneous motions propagates to all paired motions, on the original
incidence relation, regardless of which mark was used. -/
theorem ent_orders {X : Type} {R A B C D : X → X → Prop} {x y z : X}
    (ok : cpx_datum R) (a : sc_pair R A B) (c : sc_pair R C D)
    (ac : Chain A C x y) (ca : Chain C A x z) : SameRow R y z := by
  have k := cpx_exact.mp ok
  obtain ⟨e,o,M,h⟩ := k.2
  have frame := rdr_marked.mp h
  obtain ⟨symm,T,G,t,g⟩ := cf_marked.mp ⟨M,oc_forward frame⟩
  have process := (uc_before symm t g).mp
    ((oc_products frame).mp ((rdr_products frame).mp k.1))
  exact (lm_twist_row symm t).mp (uc_pairs process ((phl_pair symm t g).mp c)
    ((phl_pair symm t g).mp a) ac ca)

/-- The old oriented product test is equivalent to survival of one
positive entry for every two simultaneous motions. The entry can
be chosen anywhere and independently for each trial. -/
theorem ent_sparse (h : cpx_base Q e o M) (r : rg_recur Q M) :
    pmx_datum Q ↔
    ∀ D H, pmv_pair Q D D → pmv_pair Q H H → ent_survives Q D H := by
  have frame := cpx_marked.mp ⟨h,r⟩
  have compare := (rdr_products frame).trans (oc_products frame)
  have bridge {D} (d : sc_pair Q D D) : Bridge Q Q D :=
    ⟨d.1.1,d.1.2.1,fun a b => d.2.2 a b⟩
  constructor
  · intro ok D H d p
    have u := (cpx_pairs h).1 _ _ d
    have v := (cpx_pairs h).1 _ _ p
    exact (ent_overlap (bridge u) v).mpr (compare.mp (pmx_exact.mp ok).1 D H u v)
  intro all
  apply pmx_exact.mpr
  refine ⟨compare.mpr ?_,e,o,M,cpx_read h,r⟩
  intro D H d p
  exact (ent_overlap (bridge d) p).mp (all D H (pmv_of d) (pmv_of p))

/-- Every reading survives at every pair, including negative
comparisons, and row and column motions may now be different. -/
theorem ent_every (ok : pmx_datum Q) (d : pmv_pair Q D V) (p : pmv_pair Q H J)
    (xu : D x u) (yv : V y v) : Chain H Q x y ↔ Chain H Q u v := by
  have g := pmx_contact_iff.mp ok
  obtain ⟨e,o,M,base,_⟩ := g
  have b := (cpx_pairs base).1 _ _ d
  have m := (cpx_pairs base).1 _ _ p
  obtain ⟨a,xa⟩ := m.1.1 x
  obtain ⟨i,ai⟩ := b.1.1 a
  obtain ⟨w,uw⟩ := m.1.1 u
  exact (ent_exact b m xa ai uw).mpr
    (ent_orders (pmx_contact_iff.mp ok) m b ⟨a,xa,ai⟩ ⟨u,xu,uw⟩) y v yv

#print axioms ent_orders
#print axioms ent_sparse
#print axioms ent_every
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
