import NativeTranslationCycle
import NativeTranslationCube

/-! A local criterion with one inhabited cell. Every label in that cell must hit the same transverse-silent point. Its cell at the pivot can have only the origin label. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def TwoCells (Q : X → X → Prop) (e f o a : X) :=
  Same Q f o a ∧ (∃ z, Recorded Q e f o e z) ∧
  (∀ z, Recorded Q e f o e z → Q a z) ∧
  ∀ z, Recorded Q e f a e z → z=o

def LocalTest (Q : X → X → Prop) (e f o : X) :=
  MotionCore Q e f o ∧ ∃ a, TwoCells Q e f o a

theorem TwoCells.spine (c : TwoCells Q e f o a) (d : MotionCore Q e f o) : Spine Q e f o := by
  obtain ⟨z,k⟩ := c.2.1
  exact recorded_spine d ⟨a,fun n => n z (c.2.2.1 z k),c.1⟩ k

theorem TwoCells.opposite (c : TwoCells Q e f o a) (p : Spine Q e f o) :
    Plus Q e f e a o := collapse_at_unit p ((p.low a).mpr c.1) c.2.2.2

theorem TwoCells.seed (c : TwoCells Q e f o a) (p : Spine Q e f o)
    (v : GeneratedPair Q e f e f z) : z=e := by
  have k := c.2.2.1 e (seed_row p (generated_stable Q e f).seed e)
  have j := c.2.2.1 z (seed_row p v e)
  have nz : ¬ Origin Q a := fun n => n _ k
  exact p.axis_unique (seed_radial p v) (.inl rfl)
    ((p.change ((p.low a).mpr c.1) nz _ _).mp (form_same p (p.symmetric j) (p.symmetric k)))

theorem TwoCells.start (c : TwoCells Q e f o a) (d : MotionCore Q e f o) : Start Q e f o := by
  have p := c.spine d
  have k := c.2.2.1 e (seed_row p (generated_stable Q e f).seed e)
  have v := (Seed.moves p.incidence p.moves).commute p.origin (c.opposite p)
  have r := (p.incidence.projective_plus p.moves _ _ _).mpr v
  exact ⟨weak_sketch_iff.mpr p,seed_commute p (fun _ => c.seed p),
    (contact_iff p).mpr ⟨_,_,p.origin,r.2.2.2,k⟩⟩

theorem start_cells (s : Start Q e f o) : ∃ a, TwoCells Q e f o a := by
  have p := s.1.spine
  obtain ⟨a,r,_,g⟩ := origin_probe p
  have row := seed_row p (generated_stable Q e f).seed
  have k := recorded_feedback s a e r g row
  have single (x z w : X) (u : Recorded Q e f x e z) (v : Recorded Q e f x e w) : z=w := by
    obtain ⟨_,_,_,m⟩ := dual_value p s.from_contact ((commute_abelian p).mp s.2.1) true x e
    exact (m _ ((recorded_dual s _ _ _).mp u)).trans (m _ ((recorded_dual s _ _ _).mp v)).symm
  exact ⟨a,(p.low a).mp r,⟨_,row e⟩,fun _ v => single _ _ _ (row e) v ▸ k,
    fun _ v => single _ _ _ v g⟩

theorem local_test : LocalTest Q e f o ↔ Start Q e f o :=
  ⟨fun ⟨d,_,c⟩ => c.start d,fun s => ⟨(motion_converse s.1.spine).toMotionCore,start_cells s⟩⟩

theorem local_generated : LocalTest Q e f o ↔ GeneratedTest Q e f o :=
  local_test.trans (replays_iff.symm.trans (origin_test.symm.trans generated_test.symm))

#print axioms TwoCells
#print axioms LocalTest
#print axioms TwoCells.spine
#print axioms TwoCells.opposite
#print axioms TwoCells.seed
#print axioms TwoCells.start
#print axioms start_cells
#print axioms local_test
#print axioms local_generated
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
