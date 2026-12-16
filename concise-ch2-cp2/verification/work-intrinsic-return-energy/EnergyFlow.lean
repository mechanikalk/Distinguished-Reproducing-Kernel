import ReleaseReturn
import BoundMark


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth


variable {N : X}

/-- A path of n debits, each at least u. The last balance must be
    nonnegative. The rates and intermediate balances may vary. -/
def CanPay (Q : X → X → Prop) (e f u : X) : Nat → X → Prop :=
  Nat.rec (motive := fun _ => X → Prop) (fun x => SquareValue Q e f x)
    (fun _ tail x => ∃ y c, tail y ∧ Plus Q e f y c x ∧ NormBelow Q e f u c)

theorem paid (r : ReturnsAt K e f o) (su : SquareValue (Links K) e f u)
    (mk : Mark (Links K) e N) :
    ∃ n, ∀ x v, CanPay (Links K) e f u n x → Times (Links K) e f N u v →
      NormBelow (Links K) e f v x := by
  obtain ⟨p,anc,_,_⟩ := geometry r
  have ops := Seed.moves p.incidence p.moves
  have ru := (norm_square_fixed p su).1
  refine mk.induction (fun m => ∃ n, ∀ x v, CanPay (Links K) e f u n x →
    Times (Links K) e f m u v → NormBelow (Links K) e f v x) ?_ ?_
  · intro m hm
    obtain rfl := p.pin hm
    refine ⟨0,?_⟩
    intro x v sx mul
    obtain rfl := p.incidence.rays.single (p.times_zero_left ru) mul
    have sq : SquareValue (Links K) e f x := sx
    exact ⟨x,sq,ops.commute p.origin (ops.plus_zero (norm_square_fixed p sq).1 p.origin)⟩
  rintro a b ma ⟨j,ih⟩ step
  refine ⟨j+1,?_⟩
  intro x v pay mul
  obtain ⟨y,c,tail,add,uc⟩ := pay
  obtain ⟨w,aw⟩ := p.product ma.radial ru
  have inc := p.right_dist ((p.incidence.projective_plus p.moves _ _ _).mp step)
    aw (p.unit_left ru) mul
  have ry : Radial (Links K) e y := by
    obtain ⟨_,_,g,_⟩ := add.2
    exact g.1
  obtain ⟨z,yu⟩ := ops.sum_exists p.origin ry ru
  exact norm_trans p anc
    ((norm_add_iff p (ops.commute p.origin inc) (ops.commute p.origin yu)).mpr (ih y w tail aw))
    ((norm_add_iff p yu add).mpr uc)

/-- A bound on x/u yields a finite obstruction to payment. -/
theorem cutoff (r : ReturnsAt K e f o) (su : SquareValue (Links K) e f u)
    (nu : ¬ Origin (Links K) u) (du : Times (Links K) e f d u x)
    (mk : Mark (Links K) e N) (le : NormBelow (Links K) e f d N) :
    ∃ n, ¬ CanPay (Links K) e f u (n+1) x := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have ops := Seed.moves p.incidence p.moves
  have ru := (product_axes du).2
  obtain ⟨v,nv⟩ := p.product mk.radial ru
  have xv := norm_mul p (unit_central ab) su (ab du) (ab nv) le
  obtain ⟨n,ih⟩ := paid r su mk
  refine ⟨n,?_⟩
  rintro ⟨y,c,tail,add,uc⟩
  obtain ⟨w,vu⟩ := ops.sum_exists p.origin (product_axis nv) ru
  have ry : Radial (Links K) e y := by
    obtain ⟨_,_,g,_⟩ := add.2
    exact g.1
  obtain ⟨z,yu⟩ := ops.sum_exists p.origin ry ru
  have wx := norm_trans p anc
    ((norm_add_iff p (ops.commute p.origin vu) (ops.commute p.origin yu)).mpr (ih y v tail nv))
    ((norm_add_iff p yu add).mpr uc)
  exact ((norm_strict p vu).mpr nu) (norm_antisymm p ⟨u,su,vu⟩ (norm_trans p anc wx xv))

theorem finite_energy (r : ReturnsAt K e f o)
    (bound : ∀ t, SquareValue (Links K) e f t →
      ∃ m, Mark (Links K) e m ∧ NormBelow (Links K) e f t m)
    (sx : SquareValue (Links K) e f x) (su : SquareValue (Links K) e f u)
    (nu : ¬ Origin (Links K) u) :
    ∃ n, ¬ CanPay (Links K) e f u (n+1) x := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨d,_,du,_⟩ := p.divide_right (norm_square_fixed p su).1 nu (norm_square_fixed p sx).1
  obtain ⟨m,mk,le⟩ := bound d (square_remove p (unit_central ab) su nu (ab du) sx)
  exact cutoff r su nu du mk le

theorem no_floor (r : ReturnsAt K e f o) (reports : Repeat.Reports K e o)
    (sx : SquareValue (Links K) e f x) (su : SquareValue (Links K) e f u)
    (nu : ¬ Origin (Links K) u) :
    ¬ ¬ ∃ n, ¬ CanPay (Links K) e f u (n+1) x := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  obtain ⟨d,_,du,_⟩ := p.divide_right (norm_square_fixed p su).1 nu (norm_square_fixed p sx).1
  intro deny
  apply bound_mark_reports r reports (square_remove p (unit_central ab) su nu (ab du) sx)
  rintro ⟨m,mk,le⟩
  exact deny (cutoff r su nu du mk le)

theorem paths {S : X → Prop} (hold : ∀ t, S t → SquareValue Q e f t)
    (step : ∀ t, S t → ∃ y c, S y ∧ Plus Q e f y c t ∧ NormBelow Q e f u c)
    (sx : S x) (n : Nat) : CanPay Q e f u n x := by
  induction n generalizing x with
  | zero => exact hold x sx
  | succ n ih =>
    obtain ⟨y,c,sy,add,le⟩ := step x sx
    exact ⟨y,c,ih sy,add,le⟩

#print axioms CanPay
#print axioms paid
#print axioms cutoff
#print axioms finite_energy
#print axioms no_floor
#print axioms paths
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
