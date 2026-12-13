import NativeSignedMeasuresBoundary

/-! The input is a single compact graph with no sign, mark or channel tag supplied. Read both signed metrics, including the partial domain, from that graph. -/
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
variable {U V W : X → X → Prop} {n h q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def SignedRead (A : X → X → X → Prop) (sign : Bool) (x y q t : X) :=
  ∃ u, Flow.UnitMark A u ∧ metric (Flow.Contact A) u sign x y q t

def NegativeQ (A : X → X → X → Prop) (x y q : X) := ∃ t, SignedRead A false x y q t

def NegativeT (A : X → X → X → Prop) (x y t : X) := ∃ q, SignedRead A false x y q t

theorem read_signs (h : Pointed Q e) (v : Flow.Channel Q e A) (sign : Bool) (x y q t : X) :
    SignedRead A sign x y q t ↔ metric Q e sign x y q t := by
  obtain ⟨b,r⟩ := channel_unit h v
  constructor
  · rintro ⟨u,d,w⟩
    obtain rfl := (r u).mp d
    exact (b.metric _ sign x y q t).mpr w
  exact fun w => ⟨e,(r e).mpr rfl,(b.metric e sign x y q t).mp w⟩

theorem read_negative (h : Pointed Q e) (v : Flow.Channel Q e A) :
    Agree (NegativeQ A) (quadrance Q e false) ∧ Agree (NegativeT A) (spread Q e false) :=
  ⟨fun x y q => exists_congr fun t => read_signs h v false x y q t,
   fun x y t => exists_congr fun q => read_signs h v false x y q t⟩

theorem read_boundary (h : Pointed Q e) (v : Flow.Channel Q e A) (x : X) :
    (MissingDiagonal (NegativeQ A) x ↔ ContactUnit Q x) ∧
    (MissingDiagonal (NegativeT A) x ↔ ContactUnit Q x) := by
  obtain ⟨l,r⟩ := read_negative h v
  obtain ⟨_,_,k⟩ := h
  have m := absent_diagonal k.realizes.spine k.realizes.anchor x
  exact ⟨(not_congr (exists_congr fun z => l x x z)).trans m.1,
    (not_congr (exists_congr fun z => r x x z)).trans m.2⟩

theorem ReadsBack.signed (v : ReadsBack A) :
    let Q := Flow.Contact A
    ∃ e f o, (∀ z, Flow.UnitMark A z ↔ z=e) ∧ Decodes Q e f o (Reconstitute A) A ∧
      (∀ sign x y q t, SignedRead A sign x y q t ↔ metric Q e sign x y q t) ∧
      (∀ x, (MissingDiagonal (NegativeQ A) x ↔ ContactUnit Q x) ∧
            (MissingDiagonal (NegativeT A) x ↔ ContactUnit Q x)) ∧
      (∀ x y, (∃ q t, SignedRead A false x y q t) ↔ FreePair Q x y) := by
  intro Q
  obtain ⟨_,e,f,o,r,j⟩ := v.recovers
  obtain ⟨u,_,_,mark,g,b⟩ := id v
  have w := g.projects.mp b
  obtain rfl := (r u).mp mark
  have d := (start_iff.mp g).realizes
  have h : Pointed Q _ := ⟨_,_,start_iff.mp g⟩
  refine ⟨_,f,o,r,j,read_signs h w,read_boundary h w,?_⟩
  intro x y
  refine Iff.trans (exists_congr fun q => exists_congr fun t => read_signs h w false x y q t) ?_
  exact Iff.trans (projection_domains d.spine d.anchor false x y).1
    (signed_domains d.spine d.anchor x y).2

#print axioms SignedRead
#print axioms NegativeQ
#print axioms NegativeT
#print axioms read_signs
#print axioms read_negative
#print axioms read_boundary
#print axioms ReadsBack.signed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
