import OrderedSplitRead

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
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
open Release RayCycle RowsTurn PolarCode
open NativeIncidencePlane (Power)

local notation "Sc" => polar_code_carrier Q e
local notation "Rc" => polar_code_carrier (Links K) e
local notation "eqc" => polar_code_eq

variable {A B C D I T U V W Z : polar_code_carrier Q e}

theorem ordered_split_axis (p : Spine Q e f o) (ii : I.val i) (ph : ordered_phase p I) :
    AxialPhase Q e f o i := by
  obtain ⟨⟨j,jj,nj⟩,_,sq,neg⟩ := ph
  have adj := (polar_code_star_read p ii).mp jj
  have sub := (polar_code_neg_read p ii).mp nj
  have eq := (polar_code_neg_read p (polar_code_one_read Q e)).mp neg
  obtain ⟨_,m⟩ := p.product adj.radial adj.1
  have s := p.left_dist sub ((polar_code_mul_read p ii ii).mp sq) m (p.times_zero_right adj.radial)
  have op := Seed.moves p.incidence p.moves
  exact ⟨j,adj,op.cancel p.origin s (op.commute p.origin eq) ▸ m,sub⟩

/-- The same half-trace computes both components. -/
def ordered_split_coordinates (p : Spine Q e f o) (I T : Sc) :=
  (ordered_split_trace p T,ordered_split_trace p (polar_code_mul p T (polar_code_star p I)))

theorem ordered_split_characterize (p : Spine Q e f o) (ab : Abelian Q e f)
    (ph : ordered_phase p I) (T A B : Sc) :
    ordered_split_pair p I T A B ↔ ordered_eq2 (ordered_split_coordinates p I T) (A,B) := by
  obtain ⟨_,_,ii,_⟩ := I.property
  obtain ⟨_,_,tt,_⟩ := T.property
  obtain ⟨a,_,aa,_⟩ := A.property
  obtain ⟨b,_,bb,_⟩ := B.property
  obtain ⟨_,adj,unit,neg⟩ := ordered_split_axis p ii ph
  have jj := (polar_code_star_read p ii).mpr adj
  obtain ⟨_,_,vv,_⟩ := (polar_code_mul p T (polar_code_star p I)).property
  have cart := Cartesian.components (a:=a) (b:=b) p ab adj unit neg ((polar_code_mul_read p tt jj).mp vv)
  refine (ordered_split_read p ii tt aa bb).trans (cart.trans ?_)
  constructor
  · rintro ⟨h,k⟩
    exact ⟨⟨_,(ordered_split_trace_read p tt).mpr h,aa⟩,
      ⟨_,(ordered_split_trace_read p vv).mpr k,bb⟩⟩
  rintro ⟨h,k⟩
  exact ⟨(ordered_split_trace_read p tt).mp ((polar_code_ext.mp h a).mpr aa),
    (ordered_split_trace_read p vv).mp ((polar_code_ext.mp k b).mpr bb)⟩

variable {J : polar_code_carrier (Links K) e}

/-- The computed coordinates are fixed, recover the scalar, and
    are unique amongst all pairs with those properties. -/
theorem ordered_split_unique (r : ReturnsAt K e f o) (ph : ordered_phase r.spine J)
    (T : Rc) :
    let p := r.spine
    let v := ordered_split_coordinates p J T
    ordered_split_pair p J T v.1 v.2 ∧
      ∀ A B, ordered_split_pair p J T A B → eqc A v.1 ∧ eqc B v.2 := by
  intro p v
  have R := polar_code_equivalence (Links K) e
  have test := ordered_split_characterize p (geometry r).2.2.1 ph T
  refine ⟨(test _ _).mpr ⟨R.refl _,R.refl _⟩,?_⟩
  intro A B h
  obtain ⟨ha,hb⟩ := (test A B).mp h
  exact ⟨R.symm ha,R.symm hb⟩

theorem ordered_split_rejoin (r : ReturnsAt K e f o) (ph : ordered_phase r.spine J)
    (A B : Rc) (fa : eqc (polar_code_star r.spine A) A)
    (fb : eqc (polar_code_star r.spine B) B) :
    ordered_eq2 (ordered_split_coordinates r.spine J
      (polar_code_add r.spine A (polar_code_mul r.spine J B))) (A,B) := by
  have R := polar_code_equivalence (Links K) e
  exact (ordered_split_characterize r.spine (geometry r).2.2.1 ph _ A B).mp
    ⟨fa,fb,R.refl _⟩

#print axioms ordered_split_axis
#print axioms ordered_split_coordinates
#print axioms ordered_split_characterize
#print axioms ordered_split_unique
#print axioms ordered_split_rejoin
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Ordered
