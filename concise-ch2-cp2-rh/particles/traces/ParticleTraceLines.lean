import ParticleTraceRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Add two gains only after evaluating both motions on the same
    section at the same input. Right distributivity supplies the sum. -/
theorem particle_trace_gain_add (w : rw_marked Q e o f M D₀ P)
    (fr : MotionGain Q e o R' F' a) (fs : MotionGain Q e o S' F' b)
    (sum : IntrinsicSum Q a b c) : TraceGain Q e o R' S' F' c := by
  intro x y z i j k l xy xz fi fj fk jk
  have aj := fr x y i j xy fi fj
  have bk := fs x z i k xz fi fk
  obtain ⟨m,ci,_⟩ := am_total w (an_sum_axis w (ad_axis w aj) (ad_axis w bk) sum) i
  have group := an_group w
  exact am_move w ci am_refl am_refl (group.single (ad_right w group sum aj bk ci) jk)

/-- On a product, each motion acts on both factors before the two
    images are added. The gains multiply in the same order. -/
theorem particle_trace_gain_product (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (prod : SectionProduct Q e o F' G' H')
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (ab : am_mul Q e o a b c) : MotionGain Q e o R' H' c := by
  intro x y p q xy hp hq
  obtain ⟨i,fi⟩ := (particle_span w kc two three sf x).1
  obtain ⟨j,gj⟩ := (particle_span w kc two three sg x).1
  obtain ⟨k,fk⟩ := (particle_span w kc two three sf y).1
  obtain ⟨l,gl⟩ := (particle_span w kc two three sg y).1
  exact aq_quad w (fr x y i k xy fi fk) (gr x y j l xy gj gl) ab
    (prod x i j p fi gj hp) (prod y k l q fk gl hq)

/-- Match the square in the cube calculation with the negative of
    the opposite phase. The comparison uses agreement of rows. -/
theorem particle_trace_phase (w : rw_marked Q e o f M D₀ P)
    (ph : SixthPair Q e o a b) (neg : IntrinsicSum Q e g o) :
    ∃ m, IntrinsicSum Q b m o ∧ am_mul Q e o a a m ∧ am_mul Q e o a m g := by
  obtain ⟨m,bm⟩ := (an_group w).reversible.onto b o
  obtain ⟨u,aa,au⟩ := sixth_cube w ph neg
  have sq := sixth_square w ph bm
  exact ⟨m,bm,sq,am_move w au am_refl (am_congr w aa sq am_refl am_refl) am_refl⟩

/-- The two reciprocal motions act on all ten witnesses at once.
    The mixed square retains unit gain in each motion. Multiplying
    by that square brings each primitive gain back in degree three. -/
theorem particle_trace_lines (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (opp : IntrinsicSum Q r h o)
    (ph : SixthPair Q e o a b)
    (fr : MotionGain Q e o R' F' a) (gr : MotionGain Q e o R' G' b)
    (fs : MotionGain Q e o S' F' b) (gs : MotionGain Q e o S' G' a)
    (all : ∀ y, H' y e)
    (sh : SectionSpan Q e o (fun _ => True) K H')
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (sa : SectionSpan Q e o (fun _ => True) K A')
    (sb : SectionSpan Q e o (fun _ => True) K B')
    (sc : SectionSpan Q e o (fun _ => True) K C')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (gg : SectionProduct Q e o G' G' C') (fa : SectionProduct Q e o F' A' D')
    (fb : SectionProduct Q e o F' B' U') (gc : SectionProduct Q e o G' C' W')
    (gb : SectionProduct Q e o G' B' V') :
    TraceGain Q e o R' S' H' r ∧ TraceGain Q e o R' S' F' e ∧ TraceGain Q e o R' S' G' e ∧
    TraceGain Q e o R' S' A' g ∧ TraceGain Q e o R' S' B' r ∧ TraceGain Q e o R' S' C' g ∧
    TraceGain Q e o R' S' D' h ∧ TraceGain Q e o R' S' U' e ∧ TraceGain Q e o R' S' V' e ∧
    TraceGain Q e o R' S' W' h ∧
    MotionGain Q e o R' D' g ∧ MotionGain Q e o S' D' g ∧
    MotionGain Q e o R' W' g ∧ MotionGain Q e o S' W' g := by
  have same : ∀ x z, H' x z → SameRow Q e z :=
    fun x _ hz => particle_section_single w kc two three sh (all x) hz
  have fixed : ∀ T', MotionGain Q e o T' H' e := fun _ x y i j _ hi hj =>
    am_move w am_one_left am_refl (same x i hi) (same y j hj)
  have rev := sixth_reverse w ph
  obtain ⟨m,bm,aa,am⟩ := particle_trace_phase w ph neg
  obtain ⟨n,an,bb,bn⟩ := particle_trace_phase w rev neg
  have total := (an_group w).reversible.toProbeSum.total
  obtain ⟨_,mn⟩ := total m n
  obtain ⟨_,add⟩ := total g g
  have mg := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w bm an rev.2.1 mn) neg)).mp mn
  have gh := (ag_rows w am_refl am_refl
    (an_unique w (raq_neg_add w neg neg two add) opp)).mp add
  have ar := particle_trace_gain_product w kc two three sf sf ff fr fr aa
  have az := particle_trace_gain_product w kc two three sf sf ff fs fs bb
  have br := particle_trace_gain_product w kc two three sf sg fg fr gr ph.2.2
  have bz := particle_trace_gain_product w kc two three sf sg fg fs gs rev.2.2
  have cr := particle_trace_gain_product w kc two three sg sg gg gr gr bb
  have cz := particle_trace_gain_product w kc two three sg sg gg gs gs aa
  have ae := am_one_right w rev.1
  have be := am_one_right w ph.1
  exact ⟨particle_trace_gain_add w (fixed R') (fixed S') two,
    particle_trace_gain_add w fr fs ph.2.1,particle_trace_gain_add w gr gs rev.2.1,
    particle_trace_gain_add w ar az mg,particle_trace_gain_add w br bz two,
    particle_trace_gain_add w cr cz (an_swap w mg),
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sf sa fa fr ar am)
      (particle_trace_gain_product w kc two three sf sa fa fs az bn) gh,
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sf sb fb fr br ae)
      (particle_trace_gain_product w kc two three sf sb fb fs bz be) ph.2.1,
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sg sb gb gr br be)
      (particle_trace_gain_product w kc two three sg sb gb gs bz ae) rev.2.1,
    particle_trace_gain_add w (particle_trace_gain_product w kc two three sg sc gc gr cr bn)
      (particle_trace_gain_product w kc two three sg sc gc gs cz am) gh,
    particle_trace_gain_product w kc two three sf sa fa fr ar am,
    particle_trace_gain_product w kc two three sf sa fa fs az bn,
    particle_trace_gain_product w kc two three sg sc gc gr cr bn,
    particle_trace_gain_product w kc two three sg sc gc gs cz am⟩

#print axioms particle_trace_gain_add
#print axioms particle_trace_gain_product
#print axioms particle_trace_phase
#print axioms particle_trace_lines
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
