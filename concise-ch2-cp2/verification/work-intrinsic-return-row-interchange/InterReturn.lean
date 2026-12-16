import InterPhase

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

variable {p q r s n g : X}

open Concise.ContactInput

/-- One return carries the weaker datum, its reconstruction, the
    common symmetry of both readings, and the reading rule itself. -/
theorem ixc_return (h : transverse Q) :
    let R := tl_missing (translateAll Q)
    ∃ e o i n K L, rax_solution Q e K L ∧ Concise.ContactInput.readings Q e K L ∧
      Concise.ContactInput.readings R e K L ∧
      IntrinsicSum Q e n o ∧ am_mul Q e o i i n ∧
      pz_description Q e o i K L ∧ pz_description R e o i K L ∧
      ∀ T, pure_chain K L
        (transverse Q ∧ rows Q ∧ Equivalent Q R ∧ transverse R ∧
          (∀ x, (il_at Q x ↔ ∃ y, Q x y) ∧
            (rw_at Q x ↔ ap_value Q e o x x e) ∧
            (ro_positive Q e o x → (rw_at Q x ↔ SameRow Q x e))) ∧
          (∃ f M D, let P := am_mul Q e o i
            rw_marked Q e o f M D P ∧ D e f ∧ sc_pair Q P P ∧
            (∀ x y z, P x y → P y z → IntrinsicSum Q x z o) ∧
            (∀ x y u v a b, P x u → P y v →
              ap_value Q e o u y a → ap_value Q e o x v b → IntrinsicSum Q a b o) ∧
            (∀ x y u v a, P x u → P y v →
              (K x y a ↔ K u v a) ∧ (L x y a ↔ L u v a)) ∧
            (∀ x y z, D x y → D y z → SameRow Q x z) ∧
            (∀ A B, sc_pair Q A B → ∀ x y z t, D x y → A x z → A y t → D z t) ∧
            ∀ x y u v a, D x u → D y v →
              (ap_value Q e o u y a ↔ ap_value Q e o x v a) ∧
              (K x y a ↔ K u v a) ∧ (L x y a ↔ L u v a)) ∧
          (∀ a U V, rax_solution Q a U V →
            ∃ H, Bridge Q Q H ∧ H e a ∧
              ∀ x y z b c d, H x b → H y c → H z d →
                (K x y z ↔ U b c d) ∧ (L x y z ↔ V b c d)) ∧
          ∀ Z W, pure_chain K L Z W → (W ↔ Z)) T → T := by
  obtain ⟨e,o,f,M,D,i,n,w,en,ii,ef,p,d2,p2,comm,dd,pp,self,skew⟩ := ixc_operators h
  have raw := ixc_rows h
  obtain ⟨d,again,_⟩ := tl_repeat raw
  have r := tl_pair w
  have b := tl_again w d r
  have s := au_build w
  have t := rax_solution_iff.mpr s
  exact ⟨_,_,i,n,_,_,t,r,b,en,ii,pz_build w en ii r,
    pz_build (au_marked d w) ((d.sum _ _ _).mp en) (au_mul d ii) b,
    au_register _ ⟨h,raw,d,ixc_iff.mpr again,fun _ => ⟨ixc_free w,un_mark_norm w,un_positive w⟩,
      ⟨f,M,D,w,ef,p,p2,skew,fun _ _ _ _ _ xu yv => ixc_values w r (pp _ _ _ _ xu yv),
        d2,comm,fun _ _ _ _ _ xu yv =>
          ⟨self _ _ _ _ _ xu yv,ixc_values w r (dd _ _ _ _ xu yv)⟩⟩,
      fun _ _ _ => un_unique t,fun _ _ => au_chain_iff s⟩ X Q e _ _ s⟩

/-- Specialize the rule to the contact relation on which the solution
    is recorded. This equivalence retains the truth obligation for Z. -/
theorem ixc_record {Z : Prop} :
    (∃ e K L, rax_solution Q e K L ∧ pure_record K (pure_record L Z)) ↔
      transverse Q ∧ Z := by
  constructor
  · rintro ⟨e,K,L,s,h⟩
    exact ⟨(ixc_solution.mp s).1,(au_both (rax_solution_iff.mp s)).mp h⟩
  rintro ⟨h,z⟩
  obtain ⟨_,_,_,_,_,_,s,_⟩ := ixc_return h
  exact ⟨_,_,_,s,(au_both (rax_solution_iff.mp s)).mpr z⟩

#print axioms ixc_return
#print axioms ixc_record
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
