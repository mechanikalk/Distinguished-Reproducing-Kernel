import ContactRoot

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l j' q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {k s : X}

namespace Contact
open EdgeTest hiding Reports
open Driven
open ActionFrame (Active Focus Branches finite_branches single active_frame local_return of_function again twin_step)
open SymReturn
open ExtensionTest
open OrbitTest
open SymmetryTest
open RankTest
open MotionTest
open ReflectionTest
open Marks
open Fibres
open ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

variable {F : X → X → X}

open Common (Restrict)

/- A failure of the entire relation is enough. It need not come
   with an exhibited missing incidence or two chosen points. -/
theorem distinction (h : Test Q e f) (proper : ¬ ∀ x y, Q x y) :
    ∃ x y : X, x≠y := by
  obtain ⟨frame,_,i,y,_,_,_,_,edge,finish,_⟩ := h
  have ready (o : X) (ho : Origin Q o) : ∀ A, ProbeSum Q A → Spine Q e f o := by
    obtain ⟨sy,thin,sec,ax,sweep⟩ := frame o ho
    apply local_sum ho _ thin sec ax sweep (fun z => z y edge)
    intro x t a
    exact sy x t (fun u ru => ⟨fun v => (ho _ v).elim,fun v => (a u ru v).elim⟩)
  obtain ⟨z,hit,one⟩ := finish _ (zero_print i) (zero_fast ready)
  have hz : Origin Q z := by
    intro w zw
    have none (u : X) (hu : Origin Q u) : False := by
      have ne : e≠u := fun eq => hu y (eq ▸ edge)
      exact silent ne ready hit one w zw
    have all (x : X) : x=z := one x fun _ _ _ v => (none _ v.2).elim
    exact proper (fun a b => (all a).symm ▸ (show Q z b from ((all w).trans (all b).symm) ▸ zw))
  exact ⟨e,z,fun eq => hz y (eq ▸ edge)⟩

theorem recover (h : Test Q e f) (proper : ¬ ∀ x y, Q x y) :
    ∃ o, Binary.Law Q e f o := by
  obtain ⟨_,_,ne⟩ := distinction h proper
  exact reconstruct h ne

theorem nonempty (h : Test Q e f) :
    (¬ ∀ x y, Q x y) ↔ ∃ x y : X, x≠y := by
  refine ⟨distinction h,?_⟩
  rintro ⟨_,_,ne⟩ all
  obtain ⟨o,b⟩ := reconstruct h ne
  exact b.1.1 o (all o o)

/- If no origin is possible, the silent expression has no samples.
   Uniqueness then proves actual equality on the whole carrier. -/
theorem collapsed (h : Test Q e f) (none : ¬ ∃ o, Origin Q o) :
    ∀ x y, x=y ∧ Q x y := by
  obtain ⟨_,_,i,y,_,_,_,_,edge,finish,_⟩ := h
  have fast : FastGraph Q e (fun n x => Mark Q e n ∧ Origin Q x) :=
    fun _ _ _ _ _ _ _ _ _ _ v => (none ⟨_,v.2⟩).elim
  obtain ⟨z,_,one⟩ := finish _ (zero_print i) fast
  have all (x : X) : x=z := one x fun _ _ _ v => (none ⟨_,v.2⟩).elim
  have eq (a b : X) := (all a).trans (all b).symm
  intro a b
  exact ⟨eq a b,eq e a ▸ (show Q e b from eq y b ▸ edge)⟩

theorem collapse_iff (h : Test Q e f) :
    (¬ ∃ o, Binary.Law Q e f o) ↔ ∀ x y, x=y ∧ Q x y := by
  constructor
  · intro no
    apply collapsed h
    rintro ⟨u,hu⟩
    exact no (recover h (fun all => hu u (all u u)))
  rintro all ⟨o,b⟩
  exact b.1.1 o (all o o).2

theorem loop_iff (h : Test Q e f) :
    Q e e ↔ ∀ x y, x=y ∧ Q x y := by
  refine ⟨fun loop => (collapse_iff h).mp ?_,fun all => (all e e).2⟩
  rintro ⟨o,b⟩
  exact Polar.clean b.1.geometry.spine b.1.geometry.anchor e loop

theorem stable (h : Test Q e f) (nn : ¬ ¬ ∃ o, Binary.Law Q e f o) :
    ∃ o, Binary.Law Q e f o :=
  recover h (fun all => nn (fun ⟨o,b⟩ => b.1.1 o (all o o)))

theorem singleton :
    let Q := fun (_ _ : Unit) => True
    Test Q () () ∧ ¬ ∃ o, Binary.Law Q () () o := by
  intro Q
  have no (x : Unit) : ¬ Origin Q x := fun h => h x True.intro
  have empty (x : Unit) : ¬ Mark Q () x :=
    fun m => m (fun _ => False) no (fun _ _ h _ => h)
  have hit (U : Unit → Unit → Prop) (z : Unit) : Intersects Q () U z :=
    fun j m => (empty j m).elim
  have same (a b : Unit) : a=b := by cases a; cases b; rfl
  have d : Bridge Q Q Eq := ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩,fun _ _ => Iff.rfl⟩
  refine ⟨⟨fun x u => (no x u).elim,Eq,(),(),d,fun h => .inl h,rfl,rfl,True.intro,
    fun U _ _ => ⟨(),hit U (),fun w _ => same w ()⟩,?_⟩,?_⟩
  · intro x _ _
    exact ⟨_,x,zero_print (),fun j _ _ m => (empty j m).elim,hit _ x,.inl rfl⟩
  rintro ⟨o,b⟩
  exact no o b.1.1

#print axioms distinction
#print axioms recover
#print axioms nonempty
#print axioms collapsed
#print axioms collapse_iff
#print axioms loop_iff
#print axioms stable
#print axioms singleton

end Contact
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
