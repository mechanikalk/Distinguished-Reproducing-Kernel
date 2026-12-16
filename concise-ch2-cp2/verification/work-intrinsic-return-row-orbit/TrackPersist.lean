import TrackSchedule
import TrackHeat
import TrackSix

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

/-- Each stage can be enlarged past any lower reading. The six labels
    are strictly ordered and each is new relative to the original stage.
    A single later stage suffices for them all, and all later stages retain
    the data. No external sequence of choices is requested. -/
def trq_persist (Q : X → X → Prop) (e o d : X) (K L : X → X → X → Prop)
    (S : Nat → X → Prop) :=
  ∀ n z, am_star Q e o z z → ro_less Q e o z d →
    ∃ x y t u a b, trq_orbit Q e o d x ∧ trq_move Q e o d x y ∧
      IntrinsicSum Q e t y ∧ IntrinsicSum Q u t o ∧ K t e a ∧ L u e b ∧
      am_mul Q e o a b e ∧ ro_less Q e o z a ∧
      (ro_less Q e o u o ∧ ro_less Q e o o t ∧ ro_less Q e o t b ∧
       ro_less Q e o b e ∧ ro_less Q e o e x ∧ ro_less Q e o x y ∧
       ro_less Q e o y a ∧ ro_less Q e o a d) ∧
      (∀ k, S n k → ¬ SameRow Q x k ∧ ¬ SameRow Q y k ∧
        ¬ SameRow Q t k ∧ ¬ SameRow Q u k ∧ ¬ SameRow Q a k ∧ ¬ SameRow Q b k) ∧
      ∃ m, n < m ∧ ∀ j, m ≤ j → (∀ k, S n k → S j k) ∧
        S j e ∧ S j o ∧ S j d ∧ S j x ∧ S j y ∧ S j t ∧ S j u ∧ S j a ∧ S j b

theorem trq_persist_iff {S : Nat → X → Prop} (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L) (hist : cu_history K L e g o S)
    (ee : IntrinsicSum (Links K) e e d) :
    trq_persist (Links K) e o d K L S ↔ trq_close (Links K) e o d K L := by
  constructor
  · intro h z sz zd
    obtain ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,ab,za,ord,_⟩ := h 0 z sz zd
    exact ⟨x,y,a,b,hx,xy,⟨t,u,et,ut,ka,lb⟩,za,ord.2.2.2.2.2.2.2,ab⟩
  intro close n z sz zd
  obtain ⟨i,p,c,_,hi,ip,cell,zc,_⟩ := close z sz zd
  have hp := trq_push hi ip
  obtain ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,px,fresh,later⟩ := trs_schedule w read hist ee hp n
  have ex := trq_le_lt w (ro_unit w) ip.2.1 (trq_band w ee hp).2.1 px
  have ord := trs_six w read ee hx xy et ut ka lb ex
  have py := ro_trans w px ((trq_grow w ee hx).2.2 _ xy)
  have pc := ((trm_cell_iff w read ip.2.1).mp cell).1
  obtain ⟨ya,ab⟩ := (trm_at w read xy.2.1 et ut).mp ⟨ka,lb⟩
  have za := ro_trans w zc (cq_strict w ip.2.1 xy.2.1 pc ya py)
  exact ⟨x,y,t,u,a,b,hx,xy,et,ut,ka,lb,ab,za,ord,fresh,later⟩

theorem trq_history_iff {S : Nat → X → Prop} (w : rw_marked (Links K) e o f M D P)
    (read : Concise.ContactInput.readings (Links K) e K L) (hist : cu_history K L e g o S)
    (ee : IntrinsicSum (Links K) e e d) :
    rg_decays K e g 3 2 ↔ trq_persist (Links K) e o d K L S :=
  (trq_heat w read hist.1 ee).2.1.trans (trq_persist_iff w read hist ee).symm

#print axioms trq_persist
#print axioms trq_persist_iff
#print axioms trq_history_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
