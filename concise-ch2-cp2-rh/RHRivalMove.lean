import RHRivalWitness

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B R S N T : X → X → Prop}
variable {U V : X → X → X → Prop}


variable {J : X → X}

theorem rival_loop (self : ∃ i, Q i i) : Equivalent (ContactLevel Q) Q :=
  fun _ _ => ⟨fun h => (h.resolve_right (fun a => a.1 self)).2,fun h => .inl ⟨self,h⟩⟩

theorem rival_swap (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (x y : X) :
    R x y ↔ Q x (J y) := by
  have h := col x (J y)
  rw [back] at h
  exact h.symm

theorem rival_origin_move (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (x : X) :
    Origin Q x ↔ Origin R x :=
  ⟨fun h y r => h (J y) ((rival_swap back col x y).mp r),
   fun h y q => h (J y) ((col x y).mp q)⟩

theorem rival_axis (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (k x : X) :
    Contact.A Q k x ↔ Contact.A R k x := by
  have rev := rival_swap back col
  exact or_congr
    ⟨fun h y => (rev x y).trans ((h (J y)).trans (rev k y).symm),
     fun h y => (col x y).trans ((h (J y)).trans (col k y).symm)⟩
    ⟨fun h ⟨y,a,b⟩ => h ⟨J y,(rev k y).mp a,(rev x y).mp b⟩,
     fun h ⟨y,a,b⟩ => h ⟨J y,(col k y).mp a,(col x y).mp b⟩⟩

theorem rival_rows (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (x y : X) :
    Q (J x) y ↔ R x y :=
  ⟨fun a => t y x ((rival_swap back col y x).mpr (s _ _ a)),
   fun a => s _ _ ((rival_swap back col y x).mp (t _ _ a))⟩

theorem rival_probes (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (k x : X) :
    Contact.A Q (J k) (J x) ↔ Contact.A R k x := by
  have row := rival_rows s t back col
  exact or_congr
    ⟨fun h y => (row x y).symm.trans ((h y).trans (row k y)),
     fun h y => (row x y).trans ((h y).trans (row k y).symm)⟩
    ⟨fun h ⟨y,a,b⟩ => h ⟨y,(row k y).mpr a,(row x y).mpr b⟩,
     fun h ⟨y,a,b⟩ => h ⟨y,(row k y).mp a,(row x y).mp b⟩⟩

theorem rival_same (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (k x y : X) :
    Same Q (J k) x y ↔ Same R k x y := by
  have probe := rival_probes s t back col k
  have rev := rival_swap back col
  apply (frame_directional s).symm.trans
  apply Iff.trans _ (frame_directional t)
  refine ⟨fun h z p => (rev x z).trans
    ((h (J z) ((probe z).mpr p)).trans (rev y z).symm),?_⟩
  intro h z p
  have eq := probe (J z)
  rw [back] at eq
  exact (col x z).trans ((h (J z) (eq.mp p)).trans (col y z).symm)

theorem rival_add_move (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (a : IntrinsicSum Q x y z) :
    IntrinsicSum R x y z := by
  obtain ⟨T,p,h⟩ := a
  refine ⟨T,⟨p.total,fun {b} hb => p.zero ((rival_origin_move back col b).mpr hb),?_⟩,h⟩
  intro k i j m n u v live ij mn imu jnv
  have same := rival_same s t back col k
  exact (same _ _).mp (p.compatible
    (fun blank => live (fun l kl => blank l ((rival_rows s t back col k l).mpr kl)))
    ((same _ _).mpr ij) ((same _ _).mpr mn) imu jnv)

theorem rival_sum_move (s : ∀ x y, Q x y → Q y x) (t : ∀ x y, R x y → R y x)
    (back : ∀ x, J (J x) = x) (col : ∀ x y, Q x y ↔ R x (J y)) (x y z : X) :
    IntrinsicSum Q x y z ↔ IntrinsicSum R x y z :=
  ⟨rival_add_move s t back col,rival_add_move t s back (rival_swap back col)⟩

#print axioms rival_loop
#print axioms rival_swap
#print axioms rival_origin_move
#print axioms rival_axis
#print axioms rival_rows
#print axioms rival_probes
#print axioms rival_same
#print axioms rival_add_move
#print axioms rival_sum_move
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
