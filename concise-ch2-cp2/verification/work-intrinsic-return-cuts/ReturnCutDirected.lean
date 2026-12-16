import ReturnCutMeet
import ReturnCutCross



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


/-- Every pair of admissible splits has a common refinement in the
    represented order. The two prior scores need not be comparable. -/
theorem kc_directed (r : ReturnsAt K e f o) (nx : x≠o)
    (g : fr_path K e f o x y i) (jz : fr_path K e f o x z j) :
    ∃ w k, fr_path K e f o x w k ∧
      NormBelow (Links K) e f k i ∧ NormBelow (Links K) e f k j := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨t,ox,_⟩ := fr_read r o x
  obtain ⟨a,_,da,sa,ta,ae,aa,tu⟩ := ct_avg r ox g
  obtain ⟨b,_,db,sb,tb,be,bb,tv⟩ := ct_avg r ox jz
  obtain ⟨c,d,cd,sc,tc,ce,ca,du,cb,dv⟩ :=
    ct_meet p anc ab sa sb (fr_interval r ox).1 (fr_live r ox) ta ae tb be aa bb tu tv
  obtain ⟨w,ow,wx⟩ := fr_realize r nx ox sc ce tc cd
  obtain ⟨k,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin
    (product_axes cd).1 (product_axes cd).2
  exact ⟨w,k,⟨t,c,d,ox,ow,wx,cd,sum⟩,positive_below_add p anc ca du sum da,
    positive_below_add p anc cb dv sum db⟩

/-- Deciding whether a given intermediate preserves the original overlap
    needs only the recovered scalar equality test. -/
theorem kc_decide (r : ReturnsAt K e f o) (x y : X) :
    (∃ d, fr_path K e f o x y d) ∨ (∀ d, ¬ fr_path K e f o x y d) := by
  have p := r.spine
  obtain ⟨t,ox,t1⟩ := fr_read r o x
  obtain ⟨a,oy,a1⟩ := fr_read r o y
  obtain ⟨b,yx,b1⟩ := fr_read r y x
  have ra := (norm_square_fixed p (fr_interval r oy).1).1
  have rb := (norm_square_fixed p (fr_interval r yx).1).1
  obtain ⟨u,prod⟩ := p.product ra rb
  rcases axis_split p (product_axis prod) (norm_square_fixed p (fr_interval r ox).1).1 with eq|ne
  · obtain ⟨_,sum⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin ra rb
    exact .inl ⟨_,t,a,b,ox,oy,yx,eq ▸ prod,sum⟩
  right
  rintro d ⟨s,c,l,xs,yc,xl,cl,_⟩
  obtain rfl := t1 s xs
  obtain rfl := a1 c yc
  obtain rfl := b1 l xl
  exact ne (p.incidence.rays.single prod cl)

#print axioms kc_directed
#print axioms kc_decide
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
