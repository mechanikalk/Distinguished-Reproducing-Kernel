import ReturnUnitOpposite
import ReturnUnitLinks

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


variable {W : X → Y → Prop} {z₁ z₂ u₁ v₁ w₁ x₁ y₁ r₁ : X}
variable {z₁' z₂' u₁' v₁' w₁' x₁' y₁' r₁' j'₁ : Y}
theorem mg_move_origin (h : Concise.ContactInput.datum Q) (fr : sgl_frame Q e o M)
    (d : Bridge Q R T) (pin : ∀ v, Origin R v → v=O) :
    Bridge (mg_other Q) (po_flip R O) T := by
  have g := (cf_unmarked (pure_back_frames.mp fr)).2.2.2
  have z := ((cf_classify g o).1).mpr rfl
  obtain ⟨v,ov⟩ := d.left o
  have dz : T o O := pin v ((d.origin ov).mp z) ▸ ov
  have u := po_carry d dz
  exact ⟨d.left,d.right,fun a b => (mg_other_eq h fr _ _).trans (u.edge a b)⟩

theorem mg_cells (d : Bridge Q R T)
    (l : ir_carry T K C) (eq : Equivalent R (Links C)) : Equivalent Q (Links K) := by
  intro x y
  obtain ⟨_,i⟩ := d.left x
  obtain ⟨_,j⟩ := d.left y
  exact (d.edge i j).trans ((eq _ _).trans (ir_links_map d l i j).symm)

/-- Every solution is simultaneously a solution to the opposite input
    with exactly the same mark and exactly the same two tables. Their
    decoded contacts are the two original relations, in one order. -/
theorem mg_dual (sol : rf_solution Q e K L) :
    rf_solution (mg_other Q) e K L ∧
    ((Equivalent Q (Links K) ∧ Equivalent (mg_other Q) (Links L)) ∨
     (Equivalent Q (Links L) ∧ Equivalent (mg_other Q) (Links K))) := by
  have h := pure_iff.mpr ⟨e,K,L,sol⟩
  obtain ⟨o,M,fr,_⟩ := pure_back sol
  have sep : DistinctAxis (mg_other Q) e := mg_other_axis h fr sol.1
  obtain ⟨_,Y,R,G,E,O,A,side,de,law,a,u,v⟩ := sol
  obtain ⟨F,st⟩ := ev_forward (rf_forward law).1
  have p := st.1.spine
  have g := mg_flip_seed st (cor_full law st)
  have eq := pure_lift_cycle st a
  have pair := mg_links st a
  rcases side with d|d
  · have rev := mg_move_origin h fr d (fun _ => p.pin)
    have b : Bridge (mg_other Q) (rf_other R A) G :=
      ⟨rev.left,rev.right,fun l j => (rev.edge l j).trans (eq _ _)⟩
    exact ⟨⟨sep,Y,R,G,E,O,A,.inr b,de,law,a,u,v⟩,.inl ⟨mg_cells d u pair.1,mg_cells rev v pair.2⟩⟩
  have rev : Bridge Q (po_flip R O) G :=
    ⟨d.left,d.right,fun l j => (d.edge l j).trans (eq _ _).symm⟩
  have flip := mg_move_origin h fr rev (fun _ z => p.pin ((cf_org g (cf_opposite g)).mp z))
  have b : Bridge (mg_other Q) R G :=
    ⟨d.left,d.right,fun l j => (flip.edge l j).trans (mg_center_flip_twice g _ _)⟩
  exact ⟨⟨sep,Y,R,G,E,O,A,.inl b,de,law,a,u,v⟩,.inr ⟨mg_cells rev v pair.2,mg_cells b u pair.1⟩⟩

theorem mg_same_solution (sol : rf_solution Q e K L) (eq : Equivalent D Q) :
    rf_solution D e K L := by
  obtain ⟨d,Y,R,G,E,O,A,side,de,law,a,u,v⟩ := sol
  have sep : DistinctAxis D e := by
    intro x y rx row
    have ray : Radial Q e x := by
      rcases rx with i|i
      · exact .inl i
      right
      rintro ⟨z,l,m⟩
      exact i ⟨z,(eq _ _).mpr l,(eq _ _).mpr m⟩
    exact d ray (fun t => (eq y t).symm.trans ((row t).trans (eq x t)))
  have lift {S : Y → Y → Prop} (b : Bridge Q S G) : Bridge D S G :=
    ⟨b.left,b.right,fun i j => (eq _ _).trans (b.edge i j)⟩
  exact ⟨sep,Y,R,G,E,O,A,side.imp lift lift,de,law,a,u,v⟩

/-- Complete fiber of the fixed ordered tables over contact relations. -/
theorem mg_exact (sol : rf_solution Q e K L) :
    rf_solution D e K L ↔ Equivalent D Q ∨ Equivalent D (mg_other Q) := by
  have pair := mg_dual sol
  refine ⟨?_,fun a => a.elim (mg_same_solution sol) (mg_same_solution pair.1)⟩
  intro other
  have via {R S : X → X → Prop} (a : Equivalent D R) (b : Equivalent S R) :
      Equivalent D S := fun x y => (a x y).trans (b x y).symm
  rcases (mg_dual other).2 with ⟨a,_⟩|⟨b,_⟩
  · exact pair.2.elim (fun u => .inl (via a u.1)) (fun u => .inr (via a u.2))
  exact pair.2.elim (fun u => .inr (via b u.2)) (fun u => .inl (via b u.1))

/-- On the original carrier, changing polarity twice is the identity
    on incidence. At each mark the entire solution sets coincide. -/
theorem mg_dual_return (h : Concise.ContactInput.datum Q) :
    Concise.ContactInput.datum (mg_other Q) ∧
    ¬ Equivalent Q (mg_other Q) ∧ Equivalent (mg_other (mg_other Q)) Q ∧
    (∀ D, Bridge (mg_other Q) (mg_other Q) D ↔ Bridge Q Q D) ∧
    (∀ e K L, rf_solution Q e K L ↔ rf_solution (mg_other Q) e K L) ∧
    ∃ e K L, rf_solution Q e K L ∧
      (∀ D, rf_solution D e K L ↔ Equivalent D Q ∨ Equivalent D (mg_other Q)) ∧
      ((Equivalent Q (Links K) ∧ Equivalent (mg_other Q) (Links L)) ∨
       (Equivalent Q (Links L) ∧ Equivalent (mg_other Q) (Links K))) := by
  obtain ⟨e,K,L,sol⟩ := pure_solution h
  exact ⟨mg_again h,mg_distinct h,mg_involutive h,fun _ => mg_symmetries h,
    fun _ _ _ => ⟨fun d => (mg_dual d).1,fun d => mg_same_solution (mg_dual d).1
      (fun x y => (mg_involutive h x y).symm)⟩,
    e,K,L,sol,fun _ => mg_exact sol,(mg_dual sol).2⟩

#print axioms mg_move_origin
#print axioms mg_cells
#print axioms mg_dual
#print axioms mg_same_solution
#print axioms mg_exact
#print axioms mg_dual_return
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
