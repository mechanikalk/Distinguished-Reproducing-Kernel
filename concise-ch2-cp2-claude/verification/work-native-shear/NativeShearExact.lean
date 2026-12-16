import NativeShearCollapse

/-! The two comparisons at the origin row and unit column determine the entire output graph. No least relation, single-valuedness, or walk is assumed in Reconstructs. -/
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

theorem Separates.restrict (s : Separates Q e o K) (t : Subtable L K) : Separates Q e o L := by
  intro a z r g h
  obtain ⟨l,d⟩ := s a z r (t _ _ _ g) (fun y => t _ _ _ (h y))
  exact ⟨l,fun v => d (t _ _ _ v)⟩

theorem table_single (h : RealizesTable Q e f o K) (l : K x y u) (r : K x y v) : u=v := by
  have p := h.spine
  have c : Abelian Q e f := (commute_abelian p).mp (start_iff.mpr h.presents).2.1
  obtain ⟨_,_,_,m⟩ := dual_value p h.anchor c true x y
  exact (m _ ((h.dual x y u).mp l)).trans (m _ ((h.dual x y v).mp r)).symm

theorem table_separates (h : RealizesTable Q e f o K) : Separates Q e o K := by
  intro a z r g t
  have edge := table_feedback h a z r g t
  exact ⟨edge,fun k => h.spine.origin a
    (h.spine.symmetric (show Q a o from (table_single h k g) ▸ edge))⟩

theorem recorded_separates (s : Start Q e f o) : Separates Q e o (Recorded Q e f) := by
  intro a z r g t
  have p := s.1.spine
  have c : Abelian Q e f := (commute_abelian p).mp s.2.1
  have edge := recorded_feedback s a z r g t
  obtain ⟨_,_,_,m⟩ := dual_value p s.from_contact c true a e
  refine ⟨edge,fun k => ?_⟩
  have eq := (m _ ((recorded_dual s _ _ _).mp k)).trans (m _ ((recorded_dual s _ _ _).mp g)).symm
  exact p.origin a (p.symmetric (show Q a o from eq ▸ edge))

theorem generated_returns (s : Start Q e f o) : ReturnsPair Q e f o (GeneratedPair Q e f) :=
  ⟨generated_stable Q e f,(recorded_separates s).restrict (fun _ _ _ h => h.2)⟩

theorem reconstructs_recorded : Reconstructs Q e f o K ↔ Start Q e f o ∧ Agree K (Recorded Q e f) := by
  constructor
  · rintro ⟨d,m,_,h,v⟩
    have s := (h.replays d m).start
    exact ⟨s,fun x y z => (v x y z).trans (value_forced s h x y z)⟩
  rintro ⟨s,k⟩
  have m := motion_converse s.1.spine
  have g := generated_returns s
  exact ⟨m.toMotionCore,m.slide,_,g,fun x y z =>
    (k x y z).trans (value_forced s g x y z).symm⟩

theorem reconstructs_iff : Reconstructs Q e f o K ↔ RealizesTable Q e f o K := by
  refine reconstructs_recorded.trans ⟨?_,?_⟩
  · rintro ⟨s,v⟩
    exact start_realizes.mpr ⟨s,fun x y z => (v x y z).trans (recorded_build s x y z)⟩
  intro k
  have s := start_iff.mpr k.presents
  exact ⟨s,(k.unique (recorded_table s)).2⟩

theorem independent_pair (p : MotionCore Q e f o) (m : ∃ M, Slide Q f M ∧ M o e)
    (a : ReturnsPair Q e f o A) (b : ReturnsPair Q e f o B) :
    Agree (ValueFrom Q e f A) (ValueFrom Q e f B) := by
  have s := (a.replays p m).start
  exact fun x y z => (value_forced s a x y z).trans (value_forced s b x y z).symm

theorem reconstructs_walk (r : Reconstructs Q e f o K) : Agree K (Walk (Mask Q e o) e f o) :=
  (reconstructs_iff.mp r).exact

#print axioms Separates.restrict
#print axioms table_single
#print axioms table_separates
#print axioms recorded_separates
#print axioms reconstructs_recorded
#print axioms generated_returns
#print axioms reconstructs_iff
#print axioms independent_pair
#print axioms reconstructs_walk
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
