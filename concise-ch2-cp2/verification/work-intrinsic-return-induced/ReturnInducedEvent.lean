import ReturnInducedSlice
import ReturnGridPattern
import ReturnCubicLineHistory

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

variable {L : X → X → X → Prop}
variable {s n g : X}

variable {A B : X → X → X → X → Prop} {r q : X}

variable {Y : Type} {R : Y → Y → Prop} {T : X → Y → Prop}
variable {E F O I J : Y} {U : X → Prop} {V : Y → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}

variable {Z : Type} {P : Z → Z → Prop} {i' j' o' : Z}
variable {G : X → Z → Prop} {H : Y → Z → Prop}

open Concise.FiniteGrid

theorem idc_local {S : Nat → X → Prop} (cover : ∀ x, ∃ m, ∀ n, m ≤ n → S n x)
    (x : X) {P : Nat → Prop} (k : ∃ m, ∀ n, m ≤ n → S n x → P n) :
    ∃ m, ∀ n, m ≤ n → P n := by
  obtain ⟨a,ha⟩ := cover x
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b,fun n le => hb n (Nat.le_trans (Nat.le_add_left b a) le)
    (ha n (Nat.le_trans (Nat.le_add_right a b) le))⟩

theorem idc_witness {S : Nat → X → Prop} (cover : ∀ x, ∃ m, ∀ n, m ≤ n → S n x)
    (pattern : test Q) :
    ∃ m, ∀ n, m ≤ n → test (idc_rel Q (S n)) := by
  obtain ⟨u,v,o,i,e,b,t,r,a,s,c,w,x,y,z,d,g,m,p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,
    ⟨l₁,q₁⟩,⟨l₂,q₂⟩,⟨l₃,q₃⟩,⟨l₄,q₄⟩,⟨l₅,q₅⟩,⟨l₆,q₆⟩,⟨l₇,q₇⟩⟩ := pattern
  apply idc_local cover u
  apply idc_local cover v
  apply idc_local cover o
  apply idc_local cover i
  apply idc_local cover e
  apply idc_local cover b
  apply idc_local cover t
  apply idc_local cover r
  apply idc_local cover a
  apply idc_local cover s
  apply idc_local cover c
  apply idc_local cover w
  apply idc_local cover x
  apply idc_local cover y
  apply idc_local cover z
  apply idc_local cover d
  apply idc_local cover g
  apply idc_local cover m
  apply idc_local cover l₁
  apply idc_local cover l₂
  apply idc_local cover l₃
  apply idc_local cover l₄
  apply idc_local cover l₅
  apply idc_local cover l₆
  apply idc_local cover l₇
  refine ⟨0,?_⟩
  intro n _ hl₇ hl₆ hl₅ hl₄ hl₃ hl₂ hl₁ hm hg hd hz hy hx hw hc hs ha hr ht hb he hi ho hv hu
  exact ⟨⟨u,hu⟩,⟨v,hv⟩,⟨o,ho⟩,⟨i,hi⟩,⟨e,he⟩,⟨b,hb⟩,
    ⟨t,ht⟩,⟨r,hr⟩,⟨a,ha⟩,⟨s,hs⟩,⟨c,hc⟩,⟨w,hw⟩,
    ⟨x,hx⟩,⟨y,hy⟩,⟨z,hz⟩,⟨d,hd⟩,⟨g,hg⟩,⟨m,hm⟩,
    p₁,p₂,p₃,p₄,p₅,p₆,p₇,p₈,
    ⟨⟨l₁,hl₁⟩,q₁⟩,⟨⟨l₂,hl₂⟩,q₂⟩,⟨⟨l₃,hl₃⟩,q₃⟩,⟨⟨l₄,hl₄⟩,q₄⟩,
    ⟨⟨l₅,hl₅⟩,q₅⟩,⟨⟨l₆,hl₆⟩,q₆⟩,⟨⟨l₇,hl₇⟩,q₇⟩⟩

theorem idc_forget (p : test (idc_rel Q U)) : test Q := by
  apply Concise.FiniteGrid.transfer (G:=fun (u : Subtype U) x => u.val=x)
    (fun u => ⟨_,rfl⟩) _ p
  rintro _ _ _ _ rfl rfl
  exact Iff.rfl

theorem idc_event {S : Nat → X → Prop} (h : cu_history K L e f o S) :
    (test (Links K) ↔ ∃ m, ∀ n, m ≤ n → test (idc_rel (Links K) (S n))) ∧
    (test (Links K) ↔ ∃ n, test (idc_rel (Links K) (S n))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := h
  have witness (h : test (Links K)) : ∃ m, ∀ n, m ≤ n → test (idc_rel (Links K) (S n)) := by
    apply idc_witness _ h
    intro x
    obtain ⟨m,r⟩ := cover _ (Release.single x)
    exact ⟨m,fun n le => r n le x rfl⟩
  refine ⟨⟨witness,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨m,r⟩
    exact idc_forget (r m (Nat.le_refl m))
  · intro p
    obtain ⟨m,r⟩ := witness p
    exact ⟨m,r m (Nat.le_refl m)⟩
  rintro ⟨_,p⟩
  exact idc_forget p

#print axioms idc_local
#print axioms idc_witness
#print axioms idc_forget
#print axioms idc_event
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
