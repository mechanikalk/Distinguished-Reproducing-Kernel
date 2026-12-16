import ClosureLoop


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

variable {A B : Type}

theorem cl_union {S T : A → Prop} (fs : Batch S) (ft : Batch T) :
    Batch (fun x => S x ∨ T x) := by
  obtain ⟨U,fu,h⟩ := ft
  apply Release.reindex (S:=fun x => S x ∨ U x) _ (fun x => or_congr Iff.rfl (h x))
  refine fu (fun V => Batch (fun x => S x ∨ V x)) ?_ ?_
  · exact Release.reindex fs (fun _ => ⟨fun g => g.elim id False.elim,Or.inl⟩)
  intro V a hv
  exact Release.reindex (Release.insert a hv) (fun _ => or_assoc.symm)

theorem cl_pairs {S : A → Prop} {T : B → Prop} (fs : Batch S) (ft : Batch T) :
    Batch (fun p : A × B => S p.1 ∧ T p.2) := by
  obtain ⟨U,fu,h⟩ := fs
  apply Release.reindex (S:=fun p : A × B => U p.1 ∧ T p.2) _
    (fun p => and_congr (h p.1) Iff.rfl)
  refine fu (fun V => Batch (fun p : A × B => V p.1 ∧ T p.2)) ?_ ?_
  · exact ⟨fun _ => False,fun _ init _ => init,fun _ => ⟨And.left,False.elim⟩⟩
  intro V a hv
  have piece := script_sign_image ft (fun b p => p=(a,b))
    (fun _ _ => ⟨_,rfl⟩) (fun _ _ _ _ u v => u.trans v.symm)
  apply Release.reindex (cl_union hv piece)
  rintro ⟨x,y⟩
  constructor
  · rintro ⟨vx|eq,ty⟩
    · exact .inl ⟨vx,ty⟩
    change x=a at eq
    exact .inr ⟨y,ty,eq ▸ rfl⟩
  rintro (⟨vx,ty⟩|⟨b,tb,eq⟩)
  · exact ⟨.inl vx,ty⟩
  cases eq
  exact ⟨.inr rfl,tb⟩

/-- Allocate representatives outside a finite exclusion set. Repeated
    indices get a single representative. Distinct indices have distinct
    incidence rows. Equality is tested only on the supplied indices. -/
theorem cl_allocate {I : A → Prop} {S : X → Prop} (fi : Batch I) (fs : Batch S)
    (split : ∀ a b, I a → I b → a=b ∨ a≠b) (R : A → X → Prop)
    (supply : ∀ a, I a → ∀ T, Batch T → ∃ x, R a x ∧ ∀ t, T t → ¬ SameRow Q x t) :
    ∃ T : X → Prop, Batch T ∧ (∀ x, S x → T x) ∧ ∃ F : A → X → Prop,
      (∀ a, I a → ∃ x, F a x) ∧ (∀ a x y, F a x → F a y → x=y) ∧
      (∀ a x, F a x → I a ∧ T x ∧ R a x ∧ ∀ t, S t → ¬ SameRow Q x t) ∧
      ∀ a b x y, F a x → F b y → SameRow Q x y → a=b := by
  obtain ⟨U,fu,eq⟩ := fi
  let P := fun J : A → Prop => (∀ a, J a → I a) →
    ∃ T : X → Prop, Batch T ∧ (∀ x, S x → T x) ∧ ∃ F : A → X → Prop,
      (∀ a, J a → ∃ x, F a x) ∧ (∀ a x y, F a x → F a y → x=y) ∧
      (∀ a x, F a x → I a ∧ T x ∧ R a x ∧ ∀ t, S t → ¬ SameRow Q x t) ∧
      ∀ a b x y, F a x → F b y → SameRow Q x y → a=b
  have init : P (fun _ => False) := fun _ => ⟨S,fs,fun _ h => h,fun _ _ => False,
    fun _ h => h.elim,fun _ _ _ h => h.elim,fun _ _ h => h.elim,fun _ _ _ _ h => h.elim⟩
  have step (J : A → Prop) (a : A) (ih : P J) : P (fun b => J b ∨ b=a) := by
    intro sub
    obtain ⟨T,ft,st,F,get,one,read,pin⟩ := ih (fun i ji => sub i (.inl ji))
    have ia := sub a (.inr rfl)
    obtain ⟨z,rz,new⟩ := supply a ia T ft
    refine ⟨_,Release.insert z ft,fun x sx => .inl (st x sx),
      fun i x => (i=a ∧ x=z) ∨ (i≠a ∧ F i x),?_,?_,?_,?_⟩
    · intro i si
      rcases split i a (sub i si) ia with yes|no
      · exact ⟨z,.inl ⟨yes,rfl⟩⟩
      obtain ⟨x,fx⟩ := get i (si.resolve_right no)
      exact ⟨x,.inr ⟨no,fx⟩⟩
    · rintro i x y (⟨eq,h⟩|⟨ne,g⟩) (⟨eq',h'⟩|⟨ne',g'⟩)
      · exact h.trans h'.symm
      · exact (ne' eq).elim
      · exact (ne eq').elim
      exact one i x y g g'
    · rintro i x (⟨rfl,rfl⟩|⟨_,g⟩)
      · exact ⟨ia,.inr rfl,rz,fun t u => new t (st t u)⟩
      obtain ⟨ii,tx,rx,d⟩ := read i x g
      exact ⟨ii,.inl tx,rx,d⟩
    rintro i j x y (⟨hi,rfl⟩|⟨_,g⟩) (⟨hj,hy⟩|⟨_,g'⟩) row
    · exact hi.trans hj.symm
    · exact (new y (read _ _ g').2.1 row).elim
    · subst y
      exact (new x (read _ _ g).2.1 (fun k => (row k).symm)).elim
    exact pin _ _ _ _ g g' row
  obtain ⟨T,ft,st,F,get,rest⟩ := fu P init step (fun i => (eq i).mpr)
  exact ⟨T,ft,st,F,fun i ii => get i ((eq i).mp ii),rest⟩

#print axioms cl_union
#print axioms cl_pairs
#print axioms cl_allocate
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
