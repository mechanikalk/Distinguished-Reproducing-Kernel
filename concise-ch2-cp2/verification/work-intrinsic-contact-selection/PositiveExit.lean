import PositiveFresh
import PositiveJoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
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
open NativeIncidencePlane (Power)

/-- Every finite history containing a live diagonal admits a fresh
    diagonal whose next reading is already specified by an old one. -/
def positive_expand (K : X → X → X → Prop) (e : X) :=
  ∀ S : X → Prop, Batch S → (∃ x d, K x x d ∧ d≠e ∧ S d) →
    ∃ x d y t u, K x x d ∧ d≠e ∧ S d ∧ K y y t ∧ ¬ S t ∧ K t t u ∧ K d e u

variable {S : X → Prop}

/-- Stop at the first new label, testing membership only for
    axial outputs. Equality on arbitrary points is unnecessary. -/
theorem positive_exit (r : ReturnsAt K e f o) (law : positive_ladder K e)
    (batch : Batch S) (xx : K x x d) (de : d≠e) (seen : S d)
    (yy : K y y t) {n : Nat} (pow : Power (Links K) e f t (2^n) d) (fresh : ¬ S t) :
    ∃ x d y t u, K x x d ∧ d≠e ∧ S d ∧ K y y t ∧ ¬ S t ∧ K t t u ∧ K d e u := by
  obtain ⟨p,_,comm,_⟩ := geometry r
  induction n generalizing x d with
  | zero =>
    change Power (Links K) e f t 1 d at pow
    obtain ⟨_,⟨rt,rfl⟩,et⟩ := pow
    obtain rfl := p.incidence.rays.single et (p.unit_left rt)
    exact (fresh seen).elim
  | succ n ih =>
    obtain ⟨z,b,u,zz,bb,du⟩ := law x d xx
    have sq := (positive_step r xx zz).mp ⟨u,bb,du⟩
    have rb := (product_axes sq).1
    obtain ⟨U,fin,same⟩ := batch
    rcases Release.search fin (fun a => a=b) (fun a _ => Growth.test_label p rb a) with
      ⟨v,su,vb⟩ | miss
    · subst v
      have sb := (Temperature.diagonal r zz).1
      have be : b≠e := by
        intro eq
        subst b
        exact de (p.incidence.rays.single sq (p.unit_left rb))
      obtain ⟨a,ta,ra,_⟩ := Temperature.powers p (Range.paired_output r yy) (2^n)
      obtain ⟨_,aa⟩ := p.product ra ra
      have sq2 : Power (Links K) e f a 2 _ := ⟨a,⟨e,⟨ra,rfl⟩,p.unit_left ra⟩,aa⟩
      have td := Temperature.multiply_exponents p ta sq2
      rw [Nat.pow_succ] at pow
      obtain ⟨_,_,_,only⟩ := Temperature.powers p (Range.paired_output r yy) (2^n*2)
      have eq := (only _ td).trans (only d pow).symm
      have ab := ordered_heat_root_unique p comm (Temperature.at_power r yy ta).1 sb
        (show Times (Links K) e f a a d from eq ▸ aa) sq
      exact ih zz be ((same _).mpr su) (ab ▸ ta)
    exact ⟨x,d,z,b,u,xx,de,seen,zz,fun s => miss b ((same _).mp s) rfl,bb,du⟩

#print axioms positive_expand
#print axioms positive_exit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
