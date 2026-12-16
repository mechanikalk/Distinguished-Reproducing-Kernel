import NativeIntrinsicBitsEntry

/-! Restrict the possible points by one incidence observation. Keep every strict restriction at once so that an early empty row cannot end the process. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Numeral Same Plus Times Corner Grid)
open PencilMoves (zero_axis)

variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i x y q s t u v a b r z w k n j l d : X}
variable {M N D T S : X → X → Prop}

variable {U V : X → Prop} {F G : (X → Prop) → Prop}

def FullRow (U : X → Prop) := ∀ x, U x

def RowCut (Q : X → X → Prop) (U V : X → Prop) :=
  ∃ a b, U b ∧ ¬ Q a b ∧ ∀ x, V x ↔ U x ∧ Q a x

def Narrow (Q : X → X → Prop) (F : (X → Prop) → Prop) (V : X → Prop) :=
  ∃ U, F U ∧ RowCut Q U V

def CanNarrow (Q : X → X → Prop) (F : (X → Prop) → Prop) :=
  ∃ V, Narrow Q F V

def RowStages (Q M : X → X → Prop) (e : X) (F : (X → Prop) → Prop) (t : X) :=
  ∀ R : ((X → Prop) → Prop) → X → Prop, R FullRow e →
    (∀ G a b, R G a → CanNarrow Q G → M a b → R (Narrow Q G) b) → R F t

def AtHeight (Q M : X → X → Prop) (e t : X) :=
  ∃ F, RowStages Q M e F t ∧ ¬ CanNarrow Q F

theorem row_cut (u : U b) (m : ¬ Q a b) : RowCut Q U (fun x => U x ∧ Q a x) :=
  ⟨a,b,u,m,fun _ => Iff.rfl⟩

theorem RowStages.seed (Q M : X → X → Prop) (e : X) : RowStages Q M e FullRow e :=
  fun _ init _ => init

theorem RowStages.more (h : RowStages Q M e F x) (c : CanNarrow Q F) (a : M x y) :
    RowStages Q M e (Narrow Q F) y :=
  fun R init step => step F x y (h R init step) c a

def IncidenceHeightThree (Q : X → X → Prop) :=
  CanNarrow Q FullRow ∧ CanNarrow Q (Narrow Q FullRow) ∧
  CanNarrow Q (Narrow Q (Narrow Q FullRow)) ∧
  ¬ CanNarrow Q (Narrow Q (Narrow Q (Narrow Q FullRow)))

theorem at_height_iff (rank : IncidenceHeightThree Q) (M : X → X → Prop) (e z : X) :
    AtHeight Q M e z ↔ ∃ x y, M e x ∧ M x y ∧ M y z := by
  obtain ⟨l,r,s,done⟩ := rank
  constructor
  · rintro ⟨F,h,stop⟩
    let levels (G : (X → Prop) → Prop) (u : X) :=
      (G=FullRow ∧ u=e) ∨ (G=Narrow Q FullRow ∧ M e u) ∨
      (G=Narrow Q (Narrow Q FullRow) ∧ ∃ a, M e a ∧ M a u) ∨
      (G=Narrow Q (Narrow Q (Narrow Q FullRow)) ∧ ∃ a b, M e a ∧ M a b ∧ M b u)
    have seen : levels F z := by
      apply h levels (.inl ⟨rfl,rfl⟩)
      rintro G a b (⟨rfl,rfl⟩|⟨rfl,i⟩|⟨rfl,_,i,j⟩|⟨rfl,_⟩) n k
      · exact .inr (.inl ⟨rfl,k⟩)
      · exact .inr (.inr (.inl ⟨rfl,_,i,k⟩))
      · exact .inr (.inr (.inr ⟨rfl,_,_,i,j,k⟩))
      · exact (done n).elim
    rcases seen with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨_,p⟩
    · exact (stop l).elim
    · exact (stop r).elim
    · exact (stop s).elim
    · exact p
  rintro ⟨x,y,i,j,k⟩
  exact ⟨_,(((RowStages.seed Q M e).more l i).more r j).more s k,done⟩

#print axioms FullRow
#print axioms RowCut
#print axioms Narrow
#print axioms CanNarrow
#print axioms RowStages
#print axioms AtHeight
#print axioms row_cut
#print axioms RowStages.seed
#print axioms RowStages.more
#print axioms IncidenceHeightThree
#print axioms at_height_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
