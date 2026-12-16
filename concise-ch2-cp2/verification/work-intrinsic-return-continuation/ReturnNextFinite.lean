import ReturnNextStage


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

variable {L : X → X → X → Prop} {S T U V : X → Prop}
variable {put : Nat → X} {C : Nat → X × X → X}

/-- A finite batch of preimages exists without any enumeration
    of the carrier and without choosing a global inverse. -/
theorem nx_enlarge (du : Partners K L e f o) (fs : Batch S) :
    ∃ U, Batch U ∧ U e ∧ (∀ x, S x → U x) ∧
      ∀ d, nx_labels K L S d → cl_emits K U d := by
  obtain ⟨W,fin,eq⟩ := nx_finite du fs
  have aux : (∀ z, W z → nx_labels K L S z) →
      ∃ U, Batch U ∧ U e ∧ (∀ x, S x → U x) ∧ ∀ d, W d → cl_emits K U d := by
    refine fin (fun B => (∀ z, B z → nx_labels K L S z) →
      ∃ U, Batch U ∧ U e ∧ (∀ x, S x → U x) ∧ ∀ d, B d → cl_emits K U d) ?_ ?_
    · exact fun _ => ⟨_,Release.insert e fs,.inr rfl,fun _ h => .inl h,fun _ z => z.elim⟩
    intro B x ih sub
    obtain ⟨U,fu,ue,keep,cover⟩ := ih (fun _ h => sub _ (.inl h))
    have one : ∃ a b, K a b x := by
      rcases sub x (.inr rfl) with ⟨a,b,_,_,l⟩|⟨a,b,_,_,l⟩
      · exact ⟨a,b,l⟩
      obtain ⟨c,ce⟩ := nx_positive du l
      exact ⟨c,e,ce⟩
    obtain ⟨a,b,ab⟩ := one
    refine ⟨_,Release.insert b (Release.insert a fu),.inl (.inl ue),
      fun _ h => .inl (.inl (keep _ h)),?_⟩
    rintro d (bd|rfl)
    · obtain ⟨c,j,uc,uj,cj⟩ := cover d bd
      exact ⟨c,j,.inl (.inl uc),.inl (.inl uj),cj⟩
    exact ⟨a,b,.inl (.inr rfl),.inr rfl,ab⟩
  obtain ⟨U,fu,ue,keep,cover⟩ := aux fun z => (eq z).mpr
  exact ⟨U,fu,ue,keep,fun z h => cover z ((eq z).mp h)⟩

theorem nx_extend (du : Partners K L e f o) (h : nx_return K L)
    (fs : Batch S) (live : ∃ z, S z) :
    ∃ T, cl_larger K S T ∧ nx_stage K L S T := by
  have extend := cl_extend (datum_returns_at du.1) ((nx_full du).mp h) (S:=S)
  obtain ⟨U,fu,ue,old,inc⟩ := nx_enlarge du fs
  obtain ⟨T,g⟩ := extend fs live
  obtain ⟨V,k⟩ := cl_extend (datum_returns_at du.1) ((nx_full du).mp h) fu ⟨e,ue⟩
  exact ⟨_,nx_larger g k.1,nx_install du old inc k fun _ h => .inr h⟩

/-- Only four inputs have to occur together once. No property of
    the next state beyond the two reported readings is needed. -/
theorem nx_four (grow : ∀ S : X → Prop, Batch S → (∃ x, S x) → ∃ T, nx_stage K L S T) :
    nx_return K L := by
  rintro x y ⟨a,b,g⟩ ⟨c,d,l⟩
  let S := fun z => ((z=a ∨ z=b) ∨ z=c) ∨ z=d
  have fs : Batch S := Release.insert d (Release.insert c (Release.insert b (Release.single a)))
  have sa : S a := .inl (.inl (.inl rfl))
  have sb : S b := .inl (.inl (.inr rfl))
  have sc : S c := .inl (.inr rfl)
  have sd : S d := .inr rfl
  obtain ⟨_,_,read⟩ := grow S fs ⟨_,sa⟩
  have sx : nx_labels K L S x := g.imp (fun h => ⟨a,b,sa,sb,h⟩) (fun h => ⟨a,b,sa,sb,h⟩)
  have sy : nx_labels K L S y := l.imp (fun h => ⟨c,d,sc,sd,h⟩) (fun h => ⟨c,d,sc,sd,h⟩)
  obtain ⟨i,j,u,v,_,_,_,_,pair,both⟩ := read x y sx sy
  exact ⟨u,v,⟨i,j,pair⟩,both⟩

#print axioms nx_enlarge
#print axioms nx_extend
#print axioms nx_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
