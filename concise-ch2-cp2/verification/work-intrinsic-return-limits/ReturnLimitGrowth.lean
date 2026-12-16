import ReturnLimitEscape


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

/-- A legal next state can contain a new value missed by a given
    countable schedule, including all pairs evaluated within each
    scheduled batch. That same value occurs as a joint quadrance and
    in both unit columns, with all witnesses in the new state. -/
theorem lim_fresh (r : ReturnsAt K e f o) (h : rf_law (Links K) e o)
    (c : lim_table K e) (small : Batch U) (live : ∃ x, U x)
    (S : Nat → X → Prop) (fin : ∀ n, Batch (S n)) :
    let L := Dual (Links K) e false
    ∃ W x z u v, cl_larger K U W ∧ nx_stage K L U W ∧ ro_keep (Links K) U W ∧
      W o ∧ W e ∧ W x ∧ W z ∧ W u ∧ W v ∧
      ReadQ K o x z ∧ ReadQ L o x z ∧ K u e z ∧ L v e z ∧
      ¬ U z ∧ ¬ nx_labels K L U z ∧
      ∀ n, ¬ S n z ∧ ¬ nx_labels K L (S n) z ∧
        ∀ y, S n y → ¬ ReadQ K o y z ∧ ¬ ReadQ L o y z := by
  intro L
  have q := rf_exist.mpr ⟨_,_,_,tn_direct h⟩
  obtain ⟨axis,unit,_⟩ := (rf_selection q).mp (tn_direct h)
  have b : rf_solution (Links K) e K L :=
    (rf_selection q).mpr ⟨axis,unit,(geometry r).2.2.2,fun _ _ _ => Iff.rfl⟩
  let A := fun n x => U x ∨ S n x
  let B := fun n x => A n x ∨ nx_labels K L (A n) x
  have many : ∀ n, Batch (B n) := by
    intro n
    have a := cl_union small (fin n)
    exact cl_union a (nx_finite (nx_partner r) a)
  obtain ⟨p,x,z,u,v,zero,read,other,ku,lv,miss⟩ := lim_escape b c B many
  have eq := r.spine.pin zero
  subst p
  have keep : ∀ n V, (∀ a, V a → A n a) → ¬ nx_labels K L V z := by
    rintro n V inc (⟨a,b,ha,hb,k⟩|⟨a,b,ha,hb,l⟩)
    · exact (miss n).1 (.inr (.inl ⟨a,b,inc a ha,inc b hb,k⟩))
    exact (miss n).1 (.inr (.inr ⟨a,b,inc a ha,inc b hb,l⟩))
  obtain ⟨W,l,n,k,t⟩ := lub_extend r h small live
    (Release.insert o (Release.insert e (Release.insert x (Release.insert z
      (Release.insert u (Release.single v))))))
  refine ⟨W,x,z,u,v,l,n,k,t _ (.inr rfl),t _ (.inl (.inr rfl)),t _ (.inl (.inl (.inr rfl))),
    t _ (.inl (.inl (.inl (.inr rfl)))),t _ (.inl (.inl (.inl (.inl (.inr rfl))))),
    t _ (.inl (.inl (.inl (.inl (.inl rfl))))),read,other,ku,lv,
    fun hit => (miss 0).1 (.inl (.inl hit)),keep 0 U (fun _ a => .inl a),?_⟩
  exact fun m => ⟨fun hit => (miss m).1 (.inl (.inr hit)),keep m (S m) (fun _ a => .inr a),
    fun y hy => (miss m).2 y (.inl (.inr hy))⟩

#print axioms lim_fresh
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
