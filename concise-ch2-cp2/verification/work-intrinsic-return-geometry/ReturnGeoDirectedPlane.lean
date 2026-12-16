import ReturnGeoDirectedSign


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


variable {J : X → X → Prop} {S : X → Prop}

variable {M N : X → X → Prop}

open Concise.ClaudeModel Concise.ClaudeModel.Fld
variable {F : Type} [Fld F]

def ge_direct_neg (z : Pt F) : Pt F := (-z.1,-z.2)

theorem ge_direct_inv (z : Pt F) : ge_direct_neg (ge_direct_neg z) = z :=
  pair_eq (neg_neg z.1) (neg_neg z.2)

theorem ge_direct_rad {z k : Pt F} (r : Radial Concise.ClaudeModel.Q k z) :
    Radial Concise.ClaudeModel.Q k (ge_direct_neg z) := by
  rcases decP k po with eq|ne
  · subst k
    exact .inr fun ⟨a,hit,_⟩ => not_Q_po a hit
  obtain ⟨c,rfl⟩ := dep ne (radial_det r)
  have eq : ge_direct_neg (sm c k) = sm (-c) k :=
    pair_eq (neg_mul _ _).symm (neg_mul _ _).symm
  rw [eq]
  exact radial_sm _ _

theorem ge_direct_motion_sign :
    let R := (Concise.ClaudeModel.Q : Pt F → Pt F → Prop)
    let H := fun x y : Pt F => y = ge_direct_neg x
    sc_pair R H H := by
  intro R H
  have ax (k z : Pt F) : Aligned R k z ↔ Radial R k z := by
    refine ⟨?_,fun a => ⟨_,a,fun _ => Iff.rfl⟩⟩
    rintro ⟨a,r,row⟩
    exact row_inj row ▸ r
  have line : LineMotion R H := by
    refine ⟨fun x => ⟨_,rfl⟩,fun y => ⟨ge_direct_neg y,(ge_direct_inv y).symm⟩,?_⟩
    intro x y xy k
    change y=ge_direct_neg x at xy
    subst y
    apply (ax k x).trans
    apply Iff.trans _ (ax _ _).symm
    exact ⟨ge_direct_rad,fun r => ge_direct_inv x ▸ ge_direct_rad r⟩
  refine ⟨line,line,?_⟩
  intro x y u v xu yv
  change u=ge_direct_neg x at xu
  change v=ge_direct_neg y at yv
  subst u
  subst v
  have eq : Concise.ClaudeModel.h (ge_direct_neg x) (ge_direct_neg y) =
      Concise.ClaudeModel.h x y := by
    unfold ge_direct_neg Concise.ClaudeModel.h
    dsimp
    rw [cjN,cjN,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
  change Concise.ClaudeModel.h x y = -𝟙 ↔ _ = -𝟙
  rw [eq]

theorem ge_direct_constants :
    let R := (Concise.ClaudeModel.Q : Pt F → Pt F → Prop)
    let e := (pe : Pt F)
    let a : Pt F := (𝟙,𝟙)
    R e (ge_direct_neg e) ∧ ¬ R a (ge_direct_neg a) ∧ R e (ge_direct_neg a) ∧ ¬ R a e := by
  intro R e a
  have read (z : Pt F) : R z e ↔ z.1 = -𝟙 := by
    change Concise.ClaudeModel.h z pe = -𝟙 ↔ _
    rw [h_pe]
  refine ⟨Q_symm ((read _).mpr rfl),?_,Q_symm ((read _).mpr rfl),
    fun h => one_ne_neg_one ((read a).mp h)⟩
  intro hit
  have eq := Q_symm hit
  change (-𝟙 : F) * (𝟙 : F)† + -𝟙 * (𝟙 : F)† = -𝟙 at eq
  rw [cj1,mul1] at eq
  exact neg_one_ne_zero (add_cancel (eq.trans (add0 _).symm))

#print axioms ge_direct_neg
#print axioms ge_direct_inv
#print axioms ge_direct_rad
#print axioms ge_direct_motion_sign
#print axioms ge_direct_constants
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
