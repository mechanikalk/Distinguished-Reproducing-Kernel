import ReturnEntryTimes
import ReturnPhaseShift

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

variable {a' b' x' y' z' t' u' : Y}

/-- Radial names are literal labels rather than row classes. -/
theorem ent_row_pin (h : cpx_base Q e o M) (ru : Radial Q e u)
    (row : SameRow Q u v) : v=u := by
  rcases (ent_facts h).2.2.1 _ ru with rfl|⟨_,pin⟩
  · obtain ⟨zero,only⟩ := cf_empty (rdr_geometry (cpx_read h)).2.2
    exact (only v).mp (fun k vk => zero k ((row k).mpr vk))
  exact pin v row

/-- The normalized displacement is the single increment used below. -/
theorem ent_step (h : cpx_base Q e o M) (s : sc_pair Q D D)
    (g : uc_base (ProbeHit Q D) e o N) (d : Bridge (ProbeHit Q D) R F)
    (de : F e E) (p : Spine R E I O) (sep : ∀ u v, SameRow R u v → u=v)
    (ru : Radial Q e u) (dt : F t t') (du : F u u') :
    N t u ↔ IntrinsicSum R E t' u' := by
  obtain ⟨a,ea⟩ := (cf_addition (cf_of_base g)).reversible.total e t
  obtain ⟨b,ab⟩ := d.left a
  have rhs := (ir_carry_sum d de dt ab).mp ea
  constructor
  · intro tu
    have eq := sep _ _ ((ir_push_row d du ab).mp (cf_translation g tu ea))
    exact eq.symm ▸ rhs
  intro step
  obtain ⟨v,tv⟩ := g.2.1.1.total t
  obtain rfl := sep _ _ ((sum_laws p).single step rhs)
  have row := (ir_push_row d du ab).mpr (fun _ => Iff.rfl)
  have vu := cf_translation g tv ea
  have eq := ent_row_pin h ru (v:=v) ((lm_twist_row h.1 s).mp
    (fun k => (row k).trans (vu k).symm))
  exact eq ▸ tv

/-- Only the comparison, two marks, and one increment occur in the
algorithm. Testing K(e,t)=t restricts the inputs to scalar labels. -/
def ent_add (K : X → X → X → Prop) (e o : X) (N : X → X → Prop) (a b z : X) :=
  (a=o ∧ b=z) ∨ ∃ t u, K e t t ∧ K e u u ∧ ent_mul K e a t b ∧ N t u ∧ ent_mul K e a u z

theorem ent_plus (h : cpx_base Q e o M) (ok : ent_datum Q)
    (s : sc_pair Q D D) (g : uc_base (ProbeHit Q D) e o N)
    (d : Bridge (ProbeHit Q D) R F) (de : F e E) (dz : F o O)
    (p : Spine R E I O) (sep : ∀ u v, SameRow R u v → u=v)
    (ra : Radial Q e a) (rb : Radial Q e b) (rz : Radial Q e z)
    (da : F a a') (db : F b b') (df : F z z') :
    ent_add (ent_kernel Q e) e o N a b z ↔ Plus R E I a' b' z' := by
  apply Iff.trans _ (zph_intrinsic_shift p (ent_forward h s d de p rb db)).symm
  constructor
  · rintro (⟨rfl,rfl⟩|⟨t,u,rt,ru,m,tu,n⟩)
    · exact .inl ⟨sep _ _ (d.same_row da dz),sep _ _ (d.same_row db df)⟩
    obtain ⟨i,di⟩ := d.left t
    obtain ⟨j,dj⟩ := d.left u
    exact .inr ⟨i,j,(ent_times h ok s g d de dz p sep ra rt.1 rb da di db).mp m,
      (ent_step h s g d de p sep ru.1 di dj).mp tu,
      (ent_times h ok s g d de dz p sep ra ru.1 rz da dj df).mp n⟩
  rintro (⟨rfl,rfl⟩|⟨i,j,m,ij,n⟩)
  · exact .inl ⟨ent_inj h s d ra (zero_axis (ent_facts h).1) da dz,ent_inj h s d rb rz db df⟩
  obtain ⟨t,di,_,ri⟩ := d.flip.ray de (product_axes m).2
  obtain ⟨u,dj,_,rj⟩ := d.flip.ray de (product_axes n).2
  have rt := (lm_twist_ray h.1 s).mp ri
  have ru := (lm_twist_ray h.1 s).mp rj
  exact .inr ⟨t,u,⟨rt,ent_equiv.1 _ _⟩,⟨ru,ent_equiv.1 _ _⟩,
    (ent_times h ok s g d de dz p sep ra rt rb da di db).mpr m,
    (ent_step h s g d de p sep ru di dj).mpr ij,
    (ent_times h ok s g d de dz p sep ra ru rz da dj df).mpr n⟩

#print axioms ent_row_pin
#print axioms ent_step
#print axioms ent_add
#print axioms ent_plus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
