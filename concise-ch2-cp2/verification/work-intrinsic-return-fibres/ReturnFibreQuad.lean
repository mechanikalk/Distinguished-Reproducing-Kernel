import ReturnFibreOptimum


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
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

variable {s : X}

/-- The two quadrances add to the endpoint quadrance plus their product.
    The score is their sum. -/
def fr_split (K : X → X → X → Prop) (e f o x y j : X) :=
  ∃ u w v m, ReadQ K o x u ∧ ReadQ K o y w ∧ ReadQ K y x v ∧
    Times (Links K) e f w v m ∧ Plus (Links K) e f w v j ∧ Plus (Links K) e f u m j

/-- No splitting point achieves a strictly greater sum of quadrances. -/
def fr_peak (K : X → X → X → Prop) (e f o x y : X) :=
  ∃ j, fr_split K e f o x y j ∧
    ∀ z k, fr_split K e f o x z k → NormBelow (Links K) e f j k → k=j

/-- With complementary readings, the product law becomes a quadratic
    law. The mixed term b v supplies both distributive decompositions. -/
theorem fr_quadratic (p : Spine Q e f o)
    (tu : Plus Q e f t u e) (bw : Plus Q e f b w e) (cv : Plus Q e f c v e)
    (wv : Times Q e f w v m) (sum : Plus Q e f w v j) :
    Times Q e f b c t ↔ Plus Q e f u m j := by
  have op := Seed.moves p.incidence p.moves
  have rb := ((p.incidence.projective_plus p.moves _ _ _).mpr bw).1
  have rc := ((p.incidence.projective_plus p.moves _ _ _).mpr cv).1
  obtain ⟨l,bc⟩ := p.product rb rc
  obtain ⟨s,bv⟩ := p.product rb (product_axes wv).2
  obtain ⟨z,sw⟩ := op.sum_exists p.origin (product_axis bv) (product_axes wv).1
  have ls := p.left_dist cv bc bv (p.unit_right rb)
  have sm := p.right_dist bw bv wv (p.unit_left (product_axes wv).2)
  have lz := add_chain p ls sw bw
  have mz := add_chain p (op.commute p.origin sm) sw (op.commute p.origin sum)
  constructor
  · intro h
    obtain rfl := p.incidence.rays.single bc h
    exact op.cancel p.origin lz tu ▸ op.commute p.origin mz
  intro h
  obtain rfl := op.cancel p.origin mz (op.commute p.origin h)
  exact op.cancel p.origin (op.commute p.origin lz) (op.commute p.origin tu) ▸ bc

/-- Converting a quadrance split to a path complements the score to two. -/
theorem fr_split_path (r : ReturnsAt K e f o) (ee : Plus (Links K) e f e e h)
    (g : fr_split K e f o x y j) :
    ∃ d, fr_path K e f o x y d ∧ Plus (Links K) e f d j h := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have pair {x y q : X} (g : ReadQ K x y q) :
      ∃ a, ReadS K x y a ∧ Plus (Links K) e f a q e := by
    obtain ⟨iq,is⟩ := read_both p anc ab true ag
    obtain ⟨a,met⟩ := (iq _ _ _).mp g
    exact ⟨a,(is _ _ _).mpr ⟨q,met⟩,(norm_compact p anc ab met).2.2⟩
  obtain ⟨u,w,v,m,ox,oy,yx,wv,sum,um⟩ := g
  obtain ⟨t,xt,tu⟩ := pair ox
  obtain ⟨b,yb,bw⟩ := pair oy
  obtain ⟨c,zc,cv⟩ := pair yx
  have bc := (fr_quadratic p tu bw cv wv sum).mpr um
  obtain ⟨d,bd⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axes bc).1 (product_axes bc).2
  exact ⟨d,⟨t,b,c,xt,yb,zc,bc,bd⟩,p.plus_medial bd sum bw cv ee⟩

/-- Every path yields a quadrance split with the complementary score. -/
theorem fr_path_split (r : ReturnsAt K e f o) (ee : Plus (Links K) e f e e h)
    (g : fr_path K e f o x y d) :
    ∃ j, fr_split K e f o x y j ∧ Plus (Links K) e f d j h := by
  obtain ⟨p,anc,ab,ag⟩ := geometry r
  have pair {x y a : X} (g : ReadS K x y a) :
      ∃ q, ReadQ K x y q ∧ Plus (Links K) e f a q e := by
    obtain ⟨iq,is⟩ := read_both p anc ab true ag
    obtain ⟨q,met⟩ := (is _ _ _).mp g
    exact ⟨q,(iq _ _ _).mpr ⟨a,met⟩,(norm_compact p anc ab met).2.2⟩
  obtain ⟨t,b,c,xt,yb,zc,bc,bd⟩ := g
  obtain ⟨u,ox,tu⟩ := pair xt
  obtain ⟨w,oy,bw⟩ := pair yb
  obtain ⟨v,yx,cv⟩ := pair zc
  have rw := ((p.incidence.projective_plus p.moves _ _ _).mpr bw).2.1
  have rv := ((p.incidence.projective_plus p.moves _ _ _).mpr cv).2.1
  obtain ⟨m,wv⟩ := p.product rw rv
  obtain ⟨j,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rw rv
  exact ⟨j,⟨u,w,v,m,ox,oy,yx,wv,sum,(fr_quadratic p tu bw cv wv sum).mp bc⟩,
    p.plus_medial bd sum bw cv ee⟩

/-- Taking complements in a common sum reverses the norm order. -/
theorem fr_reverse (p : Spine Q e f o)
    (dj : Plus Q e f d j h) (lk : Plus Q e f l k h) :
    NormBelow Q e f j k ↔ NormBelow Q e f l d := by
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,dk⟩ := op.sum_exists p.origin
    ((p.incidence.projective_plus p.moves _ _ _).mpr dj).1
    ((p.incidence.projective_plus p.moves _ _ _).mpr lk).2.1
  exact (norm_add_iff p dj dk).symm.trans
    (norm_add_iff p (op.commute p.origin lk) (op.commute p.origin dk))

/-- Quadrance maximization and spread minimization select the very same
    points, including when the endpoint is the origin. -/
theorem fr_peak_iff (r : ReturnsAt K e f o) :
    fr_peak K e f o x y ↔ fr_min K e f o x y := by
  have p := r.spine
  have op := Seed.moves p.incidence p.moves
  obtain ⟨_,ee⟩ := op.sum_exists p.origin (.inl rfl) (.inl rfl)
  constructor
  · rintro ⟨j,g,best⟩
    obtain ⟨d,path,dj⟩ := fr_split_path r ee g
    refine ⟨d,path,?_⟩
    intro z l trial le
    obtain ⟨k,split,lk⟩ := fr_path_split r ee trial
    obtain rfl := best z k split ((fr_reverse p dj lk).mpr le)
    exact op.cancel p.origin (op.commute p.origin lk) (op.commute p.origin dj)
  rintro ⟨d,g,best⟩
  obtain ⟨j,split,dj⟩ := fr_path_split r ee g
  refine ⟨j,split,?_⟩
  intro z k trial le
  obtain ⟨l,path,lk⟩ := fr_split_path r ee trial
  obtain rfl := best z l path ((fr_reverse p dj lk).mp le)
  exact op.cancel p.origin lk dj

#print axioms fr_split
#print axioms fr_peak
#print axioms fr_quadratic
#print axioms fr_split_path
#print axioms fr_path_split
#print axioms fr_reverse
#print axioms fr_peak_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
