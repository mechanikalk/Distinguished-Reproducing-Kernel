import ReturnNextPrepare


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

/-- Retain the old state and all of its outputs. Reproduce every
    relationship between outputs by a single edge in the next state.
    No bound, orientation, fresh row, or assignment is specified. -/
def nx_stage (K L : X → X → X → Prop) (S T : X → Prop) :=
  (∀ x, S x ∨ nx_labels K L S x → T x) ∧
    ∀ x y, nx_labels K L S x → nx_labels K L S y →
      ∃ a b u v, T a ∧ T b ∧ T u ∧ T v ∧
        ((K a b u ∧ K b a v) ∨ (L a b u ∧ L b a v)) ∧
        nx_echo K x y u v ∧ nx_echo L x y u v

theorem nx_larger (h : cl_larger K S U) (fv : Batch V) :
    cl_larger K S (fun x => U x ∨ V x) := by
  obtain ⟨fu,old,y,top,fresh,F,get,one,sep,read⟩ := h
  refine ⟨cl_union fu fv,fun _ h => .inl (old _ h),y,top,fresh,F,get,one,sep,?_⟩
  intro i x g
  obtain ⟨l,m,ux,out,s,t,us,ut,w⟩ := read i x g
  exact ⟨l,m,.inl ux,out,s,t,.inl us,.inl ut,w⟩

theorem nx_install (du : Partners K L e f o)
    (old : ∀ x, S x → U x) (inc : ∀ d, nx_labels K L S d → cl_emits K U d)
    (h : cl_larger K U V) (sub : ∀ x, V x → T x) : nx_stage K L S T := by
  obtain ⟨_,keep,y,top,_,F,get,_,_,read⟩ := h
  constructor
  · rintro x (sx|hx)
    · exact sub _ (keep _ (.inl (old x sx)))
    exact sub _ (keep _ (.inr (inc x hx)))
  intro x z sx sz
  obtain ⟨a,g⟩ := get x z (inc x sx) (inc z sz)
  obtain ⟨_,_,va,_,u,v,vu,vv,ay,ya,same,_⟩ := read _ _ g
  obtain ⟨m,um,mm⟩ := top.1
  have vy := keep _ (.inr ⟨m,m,um,um,mm⟩)
  exact ⟨a,y,u,v,sub _ va,sub _ vy,sub _ vu,sub _ vv,.inl ⟨ay,ya⟩,
    (nx_echo_iff du).mpr (.inl same)⟩

/-- Only one exhaustive history of these weak transitions is used.
    The states need not have a bound, be finite, or grow strictly. -/
theorem nx_from_history (A : Nat → X → Prop) (cover : ∀ x, ∃ n, A n x)
    (step : ∀ n, nx_stage K L (A n) (A (n+1))) : nx_return K L := by
  have stays {i j : Nat} (le : i ≤ j) {x : X} (hx : A i x) : A j x := by
    induction le with
    | refl => exact hx
    | step _ ih => exact (step _).1 _ (.inl ih)
  have eventually {x : X} (emit : ∃ a b, K a b x ∨ L a b x) :
      ∃ i, ∀ j, i ≤ j → nx_labels K L (A j) x := by
    obtain ⟨a,b,h⟩ := emit
    obtain ⟨k,ka⟩ := cover a
    obtain ⟨l,lb⟩ := cover b
    refine ⟨k+l,?_⟩
    intro j ge
    have ja := stays (Nat.le_trans (Nat.le_add_right k l) ge) ka
    have jb := stays (Nat.le_trans (Nat.le_add_left l k) ge) lb
    rcases h with g|g
    · exact .inl ⟨a,b,ja,jb,g⟩
    exact .inr ⟨a,b,ja,jb,g⟩
  intro x y hx hy
  obtain ⟨k,rx⟩ := eventually hx
  obtain ⟨l,ry⟩ := eventually hy
  obtain ⟨a,b,u,v,_,_,_,_,pair,both⟩ :=
    (step (k+l)).2 x y (rx _ (Nat.le_add_right k l)) (ry _ (Nat.le_add_left l k))
  exact ⟨u,v,⟨a,b,pair⟩,both⟩

#print axioms nx_stage
#print axioms nx_larger
#print axioms nx_install
#print axioms nx_from_history
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
