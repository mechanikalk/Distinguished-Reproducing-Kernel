import ContactMinimum
import ContactThree
import ContactLabels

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
open NativeIncidencePlane (Power)

open ScriptSign Positive
variable {P D T : X → X → Prop}

/-- One incidence at the end of a radial motion is attainable by
    repeating a single radial motion. Its witness may depend on the
    input, the endpoint and the incidence tested. -/
def contact_repeat (Q : X → X → Prop) :=
  ∀ D, Dilation Q D → ∀ x y t, D x y → Q y t →
    ∃ T z w, Dilation Q T ∧ T x z ∧ T z w ∧ Q w t

theorem contact_transfer (eq : Equivalent Q P) (test : contact_repeat Q) :
    contact_repeat P := by
  intro D d x y t xy yt
  obtain ⟨T,z,w,g,xz,zw,wt⟩ := test D ((eq.dilation D).mpr d) x y t xy ((eq _ _).mpr yt)
  exact ⟨T,z,w,(eq.dilation T).mp g,xz,zw,(eq _ _).mp wt⟩

theorem contact_square (p : Spine Q e f o) (ra : Radial Q e a)
    (hit : Q a t) (g : Dilation Q T) (ez : T e z) (zw : T z w) (wt : Q w t) :
    Times Q e f z z a := by
  have sc : ProjectiveScale Q e z z w := ⟨g.ray ez,T,w,g,ez,zw,fun _ => Iff.rfl⟩
  have mul := scaled_value p (g.ray ez) sc
  have aw : a=w := ((p.pencil ra (fun n => n _ hit) w).mpr (product_axis mul)).resolve_right
    (fun no => no ⟨_,hit,wt⟩)
  exact aw.symm ▸ mul

theorem contact_repeat_roots (r : ReturnsAt K e f o) (test : contact_repeat (Links K)) :
    script_sign_history K := by
  have p := r.spine
  apply (script_sign_history_iff r).mpr
  apply script_sign_from_squares r
  intro a ra
  rcases p.split ra with zero|na
  · obtain rfl := p.pin zero
    exact ⟨_,p.times_zero_left ra⟩
  obtain ⟨D,d,ea⟩ := p.moves.dilations a ra
  obtain ⟨_,m,c⟩ := joint_hull_polar r na
  obtain ⟨_,t,_,link⟩ := joint_hull_back r m c
  have hit := p.symmetric link
  obtain ⟨T,z,w,g,ez,zw,wt⟩ := test D d _ _ _ ea hit
  exact ⟨z,contact_square p ra hit g ez zw wt⟩

theorem contact_scale_row (p : Spine Q e f o) (xy : ProjectiveScale Q e a x y)
    (xw : ProjectiveScale Q e a x w) : SameRow Q y w := by
  obtain ⟨_,_,gx⟩ := p.cover x
  obtain ⟨_,_,au,av,gy⟩ := scaled_axes p gx xy
  obtain ⟨_,_,bu,bv,gw⟩ := scaled_axes p gx xw
  obtain rfl := p.incidence.rays.single au bu
  obtain rfl := p.incidence.rays.single av bv
  exact p.labels gy gw

/-- A single repeated motion works on the entire incidence table. -/
theorem contact_global (r : ReturnsAt K e f o) (hist : script_sign_history K)
    (eq : Equivalent Q (Links K)) (d : Dilation Q D) :
    ∃ T, Dilation Q T ∧ ∀ x y z w, D x y → T x z → T z w → SameRow Q y w := by
  have p := r.spine
  have g := (eq.dilation D).mp d
  obtain ⟨a,ea⟩ := g.total e
  obtain ⟨b,bb⟩ := script_sign_all_squares r ((script_sign_history_iff r).mp hist) a (g.ray ea)
  obtain ⟨T,h,eb⟩ := p.moves.dilations b (product_axes bb).1
  refine ⟨T,(eq.dilation T).mpr h,?_⟩
  intro x y z w xy xz zw t
  have sc : ProjectiveScale (Links K) e a x y :=
    ⟨g.ray ea,D,y,g,ea,xy,fun _ => Iff.rfl⟩
  have sq : ProjectiveScale (Links K) e a x w := (ordered_scale_square p bb).mpr
    ⟨z,⟨h.ray eb,T,z,h,eb,xz,fun _ => Iff.rfl⟩,⟨h.ray eb,T,w,h,eb,zw,fun _ => Iff.rfl⟩⟩
  exact (eq _ _).trans ((contact_scale_row p sc sq t).trans (eq _ _).symm)

theorem contact_incidence (r : ReturnsAt K e f o) (eq : Equivalent Q (Links K)) :
    contact_repeat Q ↔ script_sign_history K := by
  refine ⟨fun test => contact_repeat_roots r (contact_transfer eq test),?_⟩
  intro hist D d x y t xy yt
  obtain ⟨T,h,all⟩ := contact_global r hist eq d
  obtain ⟨z,xz⟩ := h.total x
  obtain ⟨w,zw⟩ := h.total z
  exact ⟨T,z,w,h,xz,zw,(all _ _ _ _ xy xz zw t).mp yt⟩

theorem contact_local_global (st : Start Q e f o) :
    contact_repeat Q ↔ ∀ D, Dilation Q D →
      ∃ T, Dilation Q T ∧ ∀ x y z w, D x y → T x z → T z w → SameRow Q y w := by
  obtain ⟨r,eq⟩ := tests_return (dual_tests_start.mpr st)
  refine ⟨fun test _ d => contact_global r ((contact_incidence r eq).mp test) eq d,?_⟩
  intro all D d x y t xy yt
  obtain ⟨T,h,rows⟩ := all D d
  obtain ⟨z,xz⟩ := h.total x
  obtain ⟨w,zw⟩ := h.total z
  exact ⟨T,z,w,h,xz,zw,(rows _ _ _ _ xy xz zw t).mp yt⟩

#print axioms contact_repeat
#print axioms contact_transfer
#print axioms contact_square
#print axioms contact_repeat_roots
#print axioms contact_scale_row
#print axioms contact_global
#print axioms contact_incidence
#print axioms contact_local_global
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
