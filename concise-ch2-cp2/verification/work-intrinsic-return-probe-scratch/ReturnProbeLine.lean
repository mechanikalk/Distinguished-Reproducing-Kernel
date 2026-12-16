import ReturnProbeEligible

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

/-- A calibrated relation cannot support positive diagonal readings
on different faces. The transverse trials are sufficient for this. -/
theorem pc_sides (g : cf_seed Q e o M) (turns : co_turns Q e o)
    (orbit : ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a) :
    (Q e e ∧ ∀ x, ¬ po_flip Q o x x) ∨
    (po_flip Q o e e ∧ ∀ x, ¬ Q x x) := by
  rcases (pc_static g).mp orbit with loop|opp
  · have b := cf_loop_base g turns loop
    exact .inl ⟨loop,mt_clean b.1 b.2.1 b.2.2.1 b.2.2.2⟩
  have free : ∀ x, Radial Q e x → ¬ M x x := by
    intro x _ xx
    obtain ⟨p,_,move⟩ := cf_translate g (ex_live_e g.1 g.2.1)
    obtain ⟨z,xz⟩ := p.total x
    exact move x z xz ((pc_translate g).mp opp x x z xx xz)
  exact .inr ⟨opp,mt_clean g.1 g.2.1 free turns⟩

/-- For an orbital contact on the reference axis, every paired motion
taking the reference to the contact label is already simultaneous. -/
theorem pc_pair (g : cf_seed Q e o M) (turns : co_turns Q e o)
    (orbit : ∃ G a, sc_pair Q G G ∧ G e a ∧ Q e a)
    (test : ∃ G b, sc_pair Q G G ∧ G a b ∧ Q a b)
    (d : sc_pair Q U V) (ea : U e a) : sc_pair Q U U := by
  have live := ex_live_e g.1 g.2.1
  obtain ⟨p,oo⟩ := cf_pair g d
  obtain ⟨q,fix⟩ := cf_pair g (sc_swap g.1 d)
  obtain ⟨b,eb⟩ := q.total e
  have diag : Q a a ∨ po_flip Q o a a := by
    rcases (pc_any g a).mp test with aa|⟨j,z,t⟩
    · exact .inl aa
    have eq := ((cf_empty g).2 j).mp z
    subst j
    exact .inr t
  have both : ∃ t, Q a t ∧ Q b t := by
    rcases pc_sides g turns orbit with ⟨loop,clean⟩|⟨opp,clean⟩
    · exact ⟨a,diag.resolve_right (clean a),g.1 _ _ ((d.2.2 ea eb).mp loop)⟩
    have ab := (cf_compare g (sc_swap g.1 d) eb ea).mp opp
    obtain ⟨t,neg,hit⟩ := diag.resolve_left (clean a)
    exact ⟨t,hit,(cf_read g (cf_opposite g) neg).mp ab⟩
  have zero := (cf_empty g).1
  have ne : e≠o := fun eq => live (eq.symm ▸ zero)
  have ra := ct_aligned ne g.2.2.1 (cf_aligned g p oo ea)
  have rb := ct_aligned ne g.2.2.1 (cf_aligned g q fix eb)
  have st : co_stage Q e o := ⟨g.1,zero,⟨M,g.2.1⟩,turns.1,g.2.2.1.2⟩
  obtain ⟨t,at',bt⟩ := both
  have eq := mt_separated st ra rb at' bt
  subst b
  obtain ⟨k,ek⟩ := ((cf_classify g e).2).resolve_left ne
  refine ⟨d.1,d.1,?_⟩
  intro x y u v xu yv
  obtain ⟨w,yw⟩ := q.total y
  have row := cf_rigid_contact g p q oo fix ea eb ek ek yv yw
  exact (d.2.2 xu yw).trans
    ⟨fun h => g.1 _ _ ((row u).mpr (g.1 _ _ h)),fun h => g.1 _ _ ((row u).mp (g.1 _ _ h))⟩

/-- On the actual reference line the simultaneous orbit itself is
exactly the set of labels passing the comparison. -/
theorem pc_line (h : cf_frame Q e o M) (r : Radial Q e a) :
    (∃ G b, sc_pair Q G G ∧ G a b ∧ Q a b) ↔ ∃ U, sc_pair Q U U ∧ U e a := by
  obtain ⟨_,_,turns,g⟩ := cf_unmarked h
  obtain ⟨_,_,_,f,D,q,d,fe,_,obs⟩ := h
  have orbit := (pc_probe g q d fe).mpr obs
  constructor
  · intro test
    have ne : a≠o := by
      obtain ⟨_,b,_,_,ab⟩ := test
      exact fun eq => (cf_empty g).1 b (eq ▸ ab)
    obtain ⟨U,V,p,ea⟩ := (ct_partner g.2.2.1 r).resolve_left ne
    exact ⟨U,pc_pair g turns orbit test p ea,ea⟩
  rintro ⟨U,p,ea⟩
  have b : Bridge Q Q U := ⟨p.1.1,p.1.2.1,fun l r => p.2.2 l r⟩
  exact (pc_any g a).mpr (((pc_any g e).mp orbit).imp ((b.edge ea ea).mp)
    (((po_other_map b).edge ea ea).mp))

#print axioms pc_sides
#print axioms pc_pair
#print axioms pc_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
