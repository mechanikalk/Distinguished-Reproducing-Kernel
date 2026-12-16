import ReturnBareRotation
import ReturnBarePartial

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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}
/-- An actual four-cycle on the named axis, simultaneous preservation
    of every entry and the skew-adjoint action at the same mark. -/
theorem ls_quarter (w : ls_marked Q e o f M D) :
    ∃ H i n j, pmv_pair Q H H ∧ H e i ∧ H i n ∧ H n j ∧ H j e ∧
      e≠n ∧ i≠j ∧ D f e ∧ (∃ u v, D e u ∧ D i v ∧ H u v) ∧
      ls_star Q e o e e ∧ ls_star Q e o i j ∧ mg_opposite Q i j ∧
      ls_inverse Q e i j ∧ ls_mul Q e o i i n ∧ mg_opposite Q e n ∧
      (∀ {x y z}, H x y → H y z → mg_opposite Q x z) ∧
      (∀ x y u v, H x u → H y v → ent_same Q x y u v) ∧
      ∀ x y u v z, H x y → H y u → H u v → H v z → SameRow Q z x := by
  have base := ls_base w
  have fr := (ls_frame.mp ⟨f,D,w⟩).1
  have datum := ls_input.mp ⟨e,o,M,f,D,w⟩
  obtain ⟨_,n,en,distinct⟩ := mg_law_on_names datum fr
  have neg := (mg_negative datum fr _ _).mpr en
  have pn := cf_opposite (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  obtain ⟨rn,ne⟩ := ls_image base pn.1 en
  have fe := w.2.2.2.2.2.1
  have g := w.2.2.2.2.2.2.2.2
  obtain ⟨H,J,i,u,v,p,ei,hn,eu,iv,uv,_⟩ := (g n rn).resolve_left ne
  obtain ⟨both,_,twice,j,ij,nj,je,_,star,inv,opp⟩ := ls_half_turn w neg p ei hn
  refine ⟨H,i,n,j,both,ei,hn,nj,je,?_,ij,fe,⟨u,v,eu,iv,uv⟩,
    .inr ⟨_,_,pmv_of (sc_refl Q),rfl,rfl⟩,star,opp,inv,.inr ⟨H,J,p,ei,hn⟩,neg,
    fun xy yz => twice xy yz,?_,?_⟩
  · intro eq
    exact distinct (eq ▸ (show SameRow Q e e from fun _ => Iff.rfl))
  · exact fun _ _ _ _ xu yv => ent_all (sgl_iff.mp (sgl_literal.mp datum)) both xu yv
  exact fun _ _ _ _ _ xy yu uv vz =>
    ls_period_all base p ei hn ⟨j,nj,je⟩ xy yu uv vz

/-- A common witness for local reconstruction, both tables, the
    arithmetic on the original names and its four-step symmetry. -/
theorem ls_recovery (h : Concise.ContactInput.squares Q) :
    ∃ (e o f : X) (M D : X → X → Prop) (K L : X → X → X → Prop),
      ls_marked Q e o f M D ∧ rf_solution Q e K L ∧ rf_solution (mg_other Q) e K L ∧
      (∀ R, rf_solution R e K L ↔ Equivalent R Q ∨ Equivalent R (mg_other Q)) ∧
      (∀ a b, Radial Q e a → Radial Q e b →
        (∃ z, Radial Q e z ∧ ls_add Q e o M a b z ∧ ∀ t, ls_add Q e o M a b t → t=z) ∧
        (∃ z, Radial Q e z ∧ ls_mul Q e o a b z ∧ ∀ t, ls_mul Q e o a b t → t=z) ∧
        ∃ z, Radial Q e z ∧ ls_sub Q e o M a b z ∧ ls_add Q e o M z b a ∧
          ∀ t, ls_sub Q e o M a b t → t=z) ∧
      (∀ a, Radial Q e a → a≠o →
        ∃ b, ls_inverse Q e a b ∧ ls_mul Q e o a b e ∧ ls_mul Q e o b a e ∧
          (∀ z, ls_mul Q e o a z e → z=b) ∧ ∀ z, ls_mul Q e o z a e → z=b) ∧
      ∃ H i n j, pmv_pair Q H H ∧ H e i ∧ H i n ∧ H n j ∧ H j e ∧ e≠n ∧ i≠j ∧
        ls_star Q e o e e ∧ ls_star Q e o i j ∧ mg_opposite Q i j ∧ ls_inverse Q e i j ∧
        (∀ {x y z}, H x y → H y z → mg_opposite Q x z) ∧
        ∀ x y u v, H x u → H y v → ent_same Q x y u v := by
  obtain ⟨e,o,M,f,D,w⟩ := ls_literal.mp h
  obtain ⟨K,L,sol⟩ := ls_pointed.mp ⟨o,M,f,D,w⟩
  refine ⟨e,o,f,M,D,K,L,w,sol,(mg_dual sol).1,fun _ => mg_exact sol,?_,?_,?_⟩
  · intro a b ra rb
    obtain ⟨z,rz,sub,back,only,_⟩ := ls_difference w ra rb
    exact ⟨ls_sum w ra rb,ls_product w ra rb,z,rz,sub,back,only⟩
  · intro a ra ne
    obtain ⟨_,_,b,_,_,_,_,_,_,_,_,_,inv,_,ab,ba,_,_,u,v,_⟩ := ls_reversals w ra ne
    exact ⟨b,inv,ab,ba,u,v⟩
  obtain ⟨H,i,n,j,both,ei,hn,nj,je,ne,ij,_,_,se,star,opp,inv,_,_,twice,all,_⟩ := ls_quarter w
  exact ⟨H,i,n,j,both,ei,hn,nj,je,ne,ij,se,star,opp,inv,fun xy yz => twice xy yz,all⟩

#print axioms ls_quarter
#print axioms ls_recovery
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
