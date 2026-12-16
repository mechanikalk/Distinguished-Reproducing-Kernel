import ReturnComplexFaceBase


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
variable {E F O I J : Y} {U : X → Prop}
variable {x' y' z' a' b' c' d' u' v' w' k' l' r' t' q' : Y}
variable {C D' : Y → Y → Y → Prop}
variable {V W Z P H J A₁ B₁ A₂ B₂ : X → Prop}

/-- On a compact presentation the reciprocal is symmetric and single
    valued on literal labels, including the zero convention. -/
theorem cs_face_scalar (g : gr_return Q e o M) (j : FlipLabel Q e a b) :
    FlipLabel Q e b a ∧ ∀ c, FlipLabel Q e c b → c=a := by
  obtain ⟨p,Y,R,G,E,F,O,d,sep,de,_,st,_⟩ := ir_iff.mp (ex_reconstruct (gr_exact.mp g))
  have s : DistinctAxis R E := fun _ h => sep _ _ h
  have m {x y : X} {v w : Y} (dx : G x v) (dy : G y w) :
      FlipLabel Q e x y ↔ FlipLabel R E v w :=
    or_congr (and_congr (d.origin dx) (d.origin dy)) (ir_carry_inverse p s d de dx dy)
  obtain ⟨u,da⟩ := d.left a
  obtain ⟨v,db⟩ := d.left b
  have t := (m da db).mp j
  have sp := st.1.spine
  have mul := sp.incidence.projective_times sp.moves
  constructor
  · apply (m db da).mpr
    exact t.imp And.symm (fun k => (mul _ _ _).mpr (cx_ab st ((mul _ _ _).mp k)))
  intro c k
  obtain ⟨w,dc⟩ := d.left c
  have eq := flip_label_cancel sp ((m dc db).mp k) t
  have ra : Radial Q e a := j.elim (fun z => zero_axis z.1) (fun i => i.1)
  apply p ra
  apply (ir_push_row d dc da).mpr
  subst w
  exact fun _ => Iff.rfl

theorem cs_face_inverse (h : rf_solution Q e K L) (j : FlipLabel Q e a b) :
    FlipLabel Q e b a ∧ ∀ c, FlipLabel Q e c b → c=a := by
  obtain ⟨q,_,_,g,_⟩ := po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))
  have m := (cs_face_core (e:=e) q).2
  have k := cs_face_scalar g ((m _ _).mpr j)
  exact ⟨(m _ _).mp k.1,fun c l => k.2 c ((m _ _).mpr l)⟩

/-- With one fixed opposite column, exchanging the face reads
    reciprocal labels in both directions. -/
theorem cs_face_column (h : rf_solution Q e K L) (yb : cs_face_neg Q y b) (x z : X) :
    (L x y z ↔ ∃ a, K x b a ∧ FlipLabel Q e a z) ∧
    (K x y z ↔ ∃ a, L x b a ∧ FlipLabel Q e a z) := by
  obtain ⟨q,_,_,g,r⟩ := po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))
  obtain ⟨neg,flip⟩ := cs_face_core (e:=e) q
  have t := (cs_face_at g.1).mp ((neg y b).mpr yb)
  have u := po_neg_symm g.1 t
  refine ⟨(po_pole_exchange g r t x z).1.trans (exists_congr fun _ =>
    and_congr Iff.rfl (flip _ _)), (po_pole_exchange g r u x z).2.trans ?_⟩
  refine exists_congr fun _ => and_congr Iff.rfl ((flip _ _).trans ?_)
  exact ⟨fun j => (cs_face_inverse h j).1,fun j => (cs_face_inverse h j).1⟩

theorem cs_face_both (h : rf_solution Q e K L) :
    Agree (cs_face_turn Q e K) L ∧ Agree (cs_face_turn Q e L) K := by
  have all := (cs_face_action (po_sound (ev_solution_iff.mp (rf_solution_iff.mp h))).1).1.left
  constructor
  · intro x y z
    obtain ⟨b,yb⟩ := all y
    exact ⟨fun ⟨_,n,k⟩ => (cs_face_column h n x z).1.mpr k,
      fun l => ⟨b,yb,(cs_face_column h yb x z).1.mp l⟩⟩
  intro x y z
  obtain ⟨b,yb⟩ := all y
  exact ⟨fun ⟨_,n,l⟩ => (cs_face_column h n x z).2.mpr l,
    fun k => ⟨b,yb,(cs_face_column h yb x z).2.mp k⟩⟩

#print axioms cs_face_scalar
#print axioms cs_face_inverse
#print axioms cs_face_column
#print axioms cs_face_both
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
