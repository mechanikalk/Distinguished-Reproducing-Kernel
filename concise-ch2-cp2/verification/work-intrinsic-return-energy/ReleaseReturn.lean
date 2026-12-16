import LocalSeed
import ReleaseCeiling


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


/-- A single reported table must preserve every old observation and
    exhibit a new comparison with a previously unseen output. -/
def Expands (K L : X → X → X → Prop) :=
  ∀ S, Batch S → (∃ x, S x) →
    Batch (Growth.Step K S) ∧
    (∀ x y z, S x → S y → S z → (Growth.Seen L (Growth.Step K S) x y z ↔ Growth.Seen K S x y z)) ∧
    ∃ x y, S x ∧ ¬ S y ∧ Growth.Seen K (Growth.Step K S) x x y ∧
      Growth.Seen L (Growth.Step K S) x x y

theorem expands (w : WholeComparison K) (ag : Agree K L) : Expands K L := by
  obtain ⟨e,f,o,r⟩ := comparison_one.mp w
  intro S fs inh
  obtain ⟨next,old,x,y,_,sx,ny,k,l,_⟩ := finite_return r ag fs inh
  exact ⟨next,old,x,y,sx,ny,k,l⟩

/-- Only batches of three, including repeated names, are needed for agreement.
    A singleton witnesses nontriviality and diagonal coverage. -/
theorem recover (h : Expands K L) : Agree K L ∧ Advances K := by
  constructor
  · intro x y z
    let S := fun a => (a=x ∨ a=y) ∨ a=z
    have sx : S x := .inl (.inl rfl)
    have sy : S y := .inl (.inr rfl)
    have sz : S z := .inr rfl
    have test := (h S (insert z (insert y (single x))) ⟨x,sx⟩).2.1 _ _ _ sx sy sz
    exact ⟨fun k => (test.mpr ⟨sx,sy,sz,k⟩).2.2.2,
      fun l => (test.mp ⟨.inl sx,.inl sy,.inl sz,l⟩).2.2.2⟩
  intro x
  obtain ⟨a,y,ax,ny,k,_⟩ := (h _ (single x) ⟨x,rfl⟩).2.2
  exact ⟨y,ax ▸ k.2.2.2,ny⟩

/-- The joint computation is unchanged. Its exact global return and
    nontriviality can both be recovered from finite observations. -/
theorem criterion : ReturnsAt K e f o ↔
    Expands K (SaturatedRead K e f (JointRead K e f o)) ∧
    ContactTest K e o ∧ RawOrient K e ∧ RawSwap K e f := by
  refine ⟨fun r => ⟨expands (datum_full r.datum) r.2,contacts r,r.rawOrient,r.rawSwap⟩,?_⟩
  rintro ⟨h,c,d,s⟩
  exact from_contacts (recover h).1 (recover h).2 c d s

/-- One productive reply on every batch suffices for the original test
    against every reply on arbitrary propositions about cells. -/
theorem one_reply : WholeComparison K ↔ ∃ L, FullReply K L ∧ Expands K L := by
  constructor
  · intro w
    obtain ⟨e,f,o,r⟩ := comparison_one.mp w
    obtain ⟨y,_,k,_⟩ := rises r e
    obtain ⟨L,l,_⟩ := MatchesAll.member w k
    exact ⟨L,l,expands w (MatchesAll.same w l)⟩
  rintro ⟨L,⟨e,f,o,t,_,rfl⟩,h⟩
  exact comparison_one.mpr ⟨e,f,o,t,(recover h).1⟩

theorem reflects (w : WholeComparison K) :
    Expands K K ∧ VerifiedBit K (Expands K K) ∧ ∀ L, FullReply K L → Expands K L := by
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  have h : Expands K K := expands w (fun _ _ _ => Iff.rfl)
  exact ⟨h,(r.source.verified _).mpr h,fun _ l => expands w (MatchesAll.same w l)⟩

/-- Any already proved proposition has a verified bit on every table
    passing the comparison test. No condition on infinite readings is used. -/
theorem record (P : Prop) (p : P) :
    ∀ (Y : Type) (T : Y → Y → Y → Prop), WholeComparison T → VerifiedBit T P := by
  intro Y T w
  obtain ⟨_,_,_,r⟩ := comparison_one.mp w
  exact (r.source.verified P).mpr p

#print axioms record
#print axioms Expands
#print axioms expands
#print axioms recover
#print axioms criterion
#print axioms one_reply
#print axioms reflects
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
