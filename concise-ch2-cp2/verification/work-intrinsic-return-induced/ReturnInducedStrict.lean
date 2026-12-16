import ReturnInducedUniversal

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

theorem idc_strict {S : Nat → Y → Prop} (k : cu_history C D' E F O S)
    (yes : test (Links C)) (hit : cb_target C E) :
    let R := Links C
    let V := idc_core R E F O
    let W := idc_rel R V
    let i : Subtype V := ⟨E,idc_unit R E F O⟩
    Concise.ContactInput.datum R ∧ Concise.ContactInput.datum W ∧
    gp_closed R E F O V ∧ gp_outputs R E V ∧
    rf_solution W i (idc_table C V) (idc_table D' V) ∧
    ir_carry_ops (idc_in V) W R i E ∧
    (∀ sign, ir_carry (idc_in V) (Projective.quadrance W i sign) (Projective.quadrance R E sign) ∧
      ir_carry (idc_in V) (Projective.spread W i sign) (Projective.spread R E sign)) ∧
    (∃ a b d, Plus R E F E E d ∧ V d ∧ Times R E F a a b ∧ Times R E F b a d ∧
      (¬ V a) ∧ ∃ m, ∀ n, m ≤ n → S n a ∧ S n d) ∧
    (¬ test W) ∧ (∃ m, ∀ n, m ≤ n → test (idc_rel R (S n))) ∧
    (∀ G H : Y → Subtype V → Prop, (∀ x, ∃ y, G x y) → (∀ x, ∃ y, H x y) →
      ¬ (∀ {x y i j}, G x i → H y j → (R x y ↔ W i j))) := by
  obtain ⟨X,Q,e,f,o,h,s,gen,no⟩ := ge_first
  have l := k.2.1
  have t := k.2.2.1
  have r := k.2.2.2.1
  obtain ⟨u,v,⟨G,g,_⟩,z,j,_,_,ops,meas,_⟩ := idc_chart h s gen l t
  have miss : ¬ test (idc_rel (Links C) (idc_core (Links C) E F O)) := fun w =>
    idc_no_pattern h s gen (Concise.FiniteGrid.transfer g.flip.left (fun a b => g.flip.edge a b) w)
  obtain ⟨k₁,k₂⟩ := (sgl_equation.mp r).2
  have j' : rf_solution (idc_rel (Links C) (idc_core (Links C) E F O))
      ⟨E,idc_unit _ _ _ _⟩ (idc_table C _) (idc_table D' _) := by
    obtain ⟨base,a,b⟩ := sgl_equation.mp j
    exact sgl_equation.mpr ⟨base,fun i j k => (k₁ i.val j.val k.val).trans (a i j k),
      fun i j k => (k₂ i.val j.val k.val).trans (b i j k)⟩
  refine ⟨idc_input r,z,u,v,j',ops,meas,?_,miss,(idc_event k).1.mp yes,obstruction yes miss⟩
  obtain ⟨a,b,d,sq,cu,add⟩ := (cb_image_of k.1 (fun _ _ => Iff.rfl) t.1.spine).mp hit
  obtain ⟨T,m⟩ := gp_exists h s l t gen
  have bad := gp_omit s t no (gp_grid_total s t m) (gp_grid_axis s t m (gp_one m))
    (gp_logic_plus s t m) (gp_logic_times s t m) sq cu add
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,cover,_⟩ := k
  obtain ⟨p,keep⟩ := cover _ (Release.insert a (Release.single d))
  exact ⟨a,b,d,add,u.2.1 u.1 u.1 add,sq,cu,
    fun w => bad ((idc_image h s t gen m a).mpr w),p,
    fun n le => ⟨keep n le a (.inr rfl),keep n le d (.inl rfl)⟩⟩

/-- A single solution and a proper induced part of it. The distinction
already occurs on an actual finite stage of the original history. -/
theorem idc_nested :
    ∃ (X : Type) (Q : X → X → Prop) (U : X → Prop) (F : X → Prop),
      Concise.ContactInput.datum Q ∧ Concise.ContactInput.datum (idc_rel Q U) ∧
      (∃ a, F a ∧ ¬ U a) ∧ Batch F ∧ test (idc_rel Q F) ∧
      (¬ test (idc_rel Q U)) ∧
      ∀ G H : X → Subtype U → Prop, (∀ x, ∃ y, G x y) → (∀ x, ∃ y, H x y) →
        ¬ (∀ {x y i j}, G x i → H y j → (Q x y ↔ Q i.val j.val)) := by
  obtain ⟨X,K,L,e,f,o,S,h,hit,yes⟩ := large_history
  obtain ⟨q,z,_,_,_,_,_,⟨a,_,_,_,_,_,_,bad,p,stay⟩,miss,⟨m,late⟩,no⟩ := idc_strict h yes hit
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,steps⟩ := h
  exact ⟨X,Links K,idc_core (Links K) e f o,S (p+m),q,z,
    ⟨a,(stay _ (Nat.le_add_right p m)).1,bad⟩,(steps _).1,
    late _ (Nat.le_add_left m p),miss,no⟩

#print axioms idc_strict
#print axioms idc_nested
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
