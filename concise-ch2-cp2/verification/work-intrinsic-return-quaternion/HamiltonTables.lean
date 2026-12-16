import HamiltonFresh
import ReturnTransverseLabGeometry

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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

open Concise.TransverseLab

/-- An explicit sequence of finite induced tables. Each stage adds
exactly two labels. The new orbit point meets an old label that was
silent on the entire earlier orbit. No choice of a probe is needed. -/
theorem hqm_tables {Z : Type} [Skew Z]
    (g : uc_base (TransverseLab.Q (F:=Z)) pe po (act shift)) :
    ∃ (x y : Nat → Pt Z) (S : Nat → Pt Z → Prop),
      x 0 = po ∧ (∀ n, act shift (x n) (x (n+1))) ∧
      (∀ j n, x j = x n → j=n) ∧ (∀ j n, y j = y n → j=n) ∧
      (∀ j n, x j ≠ y n) ∧ (∀ j n, TransverseLab.Q (x j) (y n) ↔ j=n+1) ∧
      (∀ n z, S n z ↔ ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)) ∧
      ∀ n, (∀ z, S n z → S (n+1) z) ∧
        (∀ z, (S (n+1) z ∧ ¬ S n z) ↔ z=x (n+1) ∨ z=y (n+1)) ∧
        (∀ v w, S n v → S n w →
          ((S (n+1) v ∧ S (n+1) w ∧ TransverseLab.Q v w) ↔
           (S n v ∧ S n w ∧ TransverseLab.Q v w))) ∧
        ¬ S n (x (n+1)) ∧ S n (y n) ∧ TransverseLab.Q (x (n+1)) (y n) := by
  let x (n : Nat) : Pt Z := Nat.rec (motive:=fun _ => Pt Z) po (fun _ q => shift q) n
  let y (n : Nat) : Pt Z := ((-Skew.inv (x (n+1)).1)⁎,𝟭)
  let S (n : Nat) (z : Pt Z) := ∃ j, j ≤ n ∧ (z=x j ∨ z=y j)
  have path (n : Nat) : gr_path (act shift) po n (x n) := by
    induction n with
    | zero => exact gr_start _ _
    | succ n p => exact gr_extend p (show act shift (x n) (x (n+1)) from rfl)
  have snd (n : Nat) : (x n).2=𝟬 := by
    induction n with
    | zero => rfl
    | succ n h => exact h
  have inj (j n : Nat) (eq : x j=x n) : j=n :=
    ((hqm_clock g (path j) (path n)).2.mp (fun z => by rw [eq]))
  have dis (j n : Nat) (eq : x j=y n) : False :=
    Skew.one_ne_zero ((congrArg Prod.snd eq).symm.trans (snd j))
  have hits (j n : Nat) : TransverseLab.Q (x j) (y n) ↔ j=n+1 := by
    have live : (x (n+1)).1 ≠ 𝟬 := fun z =>
      Nat.noConfusion (inj (n+1) 0 (TransverseLab.pair_eq z (snd (n+1))))
    have probe : -Skew.inv (x (n+1)).1 ≠ 𝟬 := fun z =>
      inv_live live (neg_inj (z.trans neg_zero.symm))
    change (x j).1 * ((-Skew.inv (x (n+1)).1)⁎)⁎ + (x j).2 * 𝟭⁎ = -𝟭 ↔ _
    rw [cjJ,snd,zero_mul,add0]
    have once : (x (n+1)).1 * -Skew.inv (x (n+1)).1 = -𝟭 := by rw [mul_neg,mulI live]
    exact ⟨fun hit => inj _ _ (TransverseLab.pair_eq
      (cancel_right probe (hit.trans once.symm)) ((snd j).trans (snd _).symm)),
      fun eq => by rw [eq]; exact once⟩
  have injy (j n : Nat) (eq : y j=y n) : j=n := by
    have h := (hits (j+1) j).mpr rfl
    rw [eq] at h
    exact Nat.noConfusion ((hits (j+1) n).mp h) (fun eq => eq)
  refine ⟨x,y,S,rfl,fun _ => rfl,inj,injy,dis,hits,fun _ _ => Iff.rfl,?_⟩
  intro n
  have keep (z : Pt Z) : S n z → S (n+1) z := fun ⟨j,le,a⟩ => ⟨j,Nat.le.step le,a⟩
  have newx : ¬ S n (x (n+1)) := by
    rintro ⟨j,le,eq|eq⟩
    · have k := inj (n+1) j eq
      subst j
      exact Nat.not_succ_le_self n le
    exact dis (n+1) j eq
  have newy : ¬ S n (y (n+1)) := by
    rintro ⟨j,le,eq|eq⟩
    · exact dis j (n+1) eq.symm
    have k := injy (n+1) j eq
    subst j
    exact Nat.not_succ_le_self n le
  refine ⟨keep,?_,fun v w a b => ⟨fun h => ⟨a,b,h.2.2⟩,
    fun h => ⟨keep v a,keep w b,h.2.2⟩⟩,newx,⟨n,Nat.le.refl,.inr rfl⟩,(hits _ _).mpr rfl⟩
  intro z
  constructor
  · rintro ⟨⟨j,le,r⟩,miss⟩
    rcases Nat.eq_or_lt_of_le le with eq|lt
    · subst j
      exact r
    exact (miss ⟨j,Nat.le_of_lt_succ lt,r⟩).elim
  rintro (rfl|rfl)
  · exact ⟨⟨_,Nat.le.refl,.inl rfl⟩,newx⟩
  exact ⟨⟨_,Nat.le.refl,.inr rfl⟩,newy⟩

#print axioms hqm_tables
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
