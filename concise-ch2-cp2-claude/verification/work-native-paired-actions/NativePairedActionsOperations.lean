import NativePairedActionsBootstrap

/-! Slides supply the successor and difference. A simultaneous change
of rows and columns supplies the product, with the zero case adjoined.
The power relation iterates this product along successive slides from
the origin. Its tests use no external numbering or truth values. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
open Seed
open NativeIncidencePlane (Radial)

def Subtract {X : Type} (K : X → X → X → Prop) (e f o x y z : X) :=
  ShiftBy (KernelEdges K) e f o y z x

def Reciprocal {X : Type} (K : X → X → X → Prop) (e o x y : X) := Apply K e o x y e

def StepMark {X : Type} (K : X → X → X → Prop) (e f o n : X) :=
  ∀ P : X → Prop, P o →
    (∀ i j, P i → ShiftBy (KernelEdges K) e f o i e j → P j) → P n

def Raise {X : Type} (K : X → X → X → Prop) (e f o x n z : X) :=
  Radial (KernelEdges K) e x ∧
    ∀ R : X → X → Prop, R o e →
      (∀ i j a b, R i a → ShiftBy (KernelEdges K) e f o i e j →
        Apply K e o a x b → R j b) → R n z

def BitPoint {X : Type} (K : X → X → X → Prop) (e o x : X) := Apply K e o x x x

def Conjunction {X : Type} (K : X → X → X → Prop) (e o x y z : X) :=
  BitPoint K e o x ∧ BitPoint K e o y ∧ Apply K e o x y z

def Disjunction {X : Type} (K : X → X → X → Prop) (e f o x y z : X) :=
  BitPoint K e o x ∧ BitPoint K e o y ∧ ∃ a b,
    ShiftBy (KernelEdges K) e f o x y a ∧ Apply K e o x y b ∧ Subtract K e f o a b z

variable {X : Type} {K : X → X → X → Prop} {e f o x y z n : X}

structure Operations (K : X → X → X → Prop) (e f o : X) : Prop where
  plus : Agree (ShiftBy (KernelEdges K) e f o) (Projective.plus (KernelEdges K) e)
  minus : Agree (Subtract K e f o) (Projective.minus (KernelEdges K) e)
  times : Agree (Apply K e o) (Projective.times (KernelEdges K) e)
  powers : Agree (Raise K e f o) (Projective.exponent (KernelEdges K) e)
  both : Agree (Conjunction K e o) (Projective.both (KernelEdges K) e)
  either : Agree (Disjunction K e f o) (Projective.either (KernelEdges K) e)
  inverse : ∀ a b, Reciprocal K e o a b ↔ Projective.inverse (KernelEdges K) e a b

theorem Frame.step_mark (d : Frame K e f o) :
    StepMark K e f o n ↔ Projective.Mark (KernelEdges K) e n :=
  ⟨fun g P zero step => g P (zero o d.origin) (fun _ _ v s => step _ _ v (d.step.mp s)),
    fun g P zero step => g P (fun _ h => (d.pin h).symm ▸ zero)
      (fun _ _ v s => step _ _ v (d.step.mpr s))⟩

theorem Frame.operations (d : Frame K e f o) : Operations K e f o := by
  have mul : Agree (Apply K e o) (Projective.times (KernelEdges K) e) :=
    fun _ _ _ => d.apply_iff.trans (d.spine.incidence.projective_times d.spine.moves _ _ _).symm
  have bit (a) : BitPoint K e o a ↔ Projective.bit (KernelEdges K) e a := mul a a a
  refine ⟨fun _ _ _ => d.step, fun _ _ _ => d.step, mul, ?_,
    fun _ _ _ => and_congr (bit _) (and_congr (bit _) (mul _ _ _)),
    fun _ _ _ => and_congr (bit _) (and_congr (bit _) (exists_congr fun _ =>
      exists_congr fun _ => and_congr d.step (and_congr (mul _ _ _) d.step))),
    fun _ _ => mul _ _ _⟩
  intro a i b
  constructor
  · exact fun g => ⟨g.1,fun R start step => g.2 R (start o d.origin)
      (fun _ _ _ _ prev inc prod => step _ _ _ _ prev (d.step.mp inc) ((mul _ _ _).mp prod))⟩
  · exact fun g => ⟨g.1,fun R start step => g.2 R (fun _ h => (d.pin h).symm ▸ start)
      (fun _ _ _ _ prev inc prod => step _ _ _ _ prev (d.step.mpr inc) ((mul _ _ _).mpr prod))⟩

theorem Sound.operations (d : Sound K e f o) : Operations K e f o := d.1.1.operations

theorem Sound.raise_value (d : Sound K e f o) (rx : Radial (KernelEdges K) e x)
    (mn : StepMark K e f o n) : AxisValue (KernelEdges K) e (Raise K e f o x n) := by
  have p := d.spine
  have advance : Projective.TotalStep (KernelEdges K) e (Radial (KernelEdges K) e)
      (fun _ a b => Projective.times (KernelEdges K) e a x b) := by
    intro _ _ _ ra
    obtain ⟨_,prod⟩ := p.product ra rx
    have mul := p.incidence.projective_times p.moves
    exact ⟨_,PencilMoves.product_axis prod,(mul _ _ _).mpr prod,
      fun _ h => p.incidence.rays.single ((mul _ _ _).mp h) prod⟩
  obtain ⟨_,rz,g,one⟩ := direct_rec_value p d.anchor (init:=e) (.inl rfl) advance
    (d.1.1.step_mark.mp mn)
  exact ⟨_,rz,(d.operations.powers _ _ _).mpr ⟨rx,g⟩,
    fun _ m => one _ ((d.operations.powers _ _ _).mp m).2⟩

theorem Frame.bit_points (d : Frame K e f o) : BitPoint K e o x ↔ x=o ∨ x=e := by
  have p := d.spine
  apply d.apply_iff.trans
  constructor
  · intro xx
    have r := (product_axes xx).1
    rcases p.split r with zero|nz
    · exact .inl (p.pin zero)
    · exact .inr (p.cancel_right nz xx (p.unit_left r))
  · rintro (h|h)
    · rw [h]
      exact p.times_zero_left (PencilMoves.zero_axis p.origin)
    · rw [h]
      exact p.unit_left (.inl rfl)

theorem Frame.conjunction (d : Frame K e f o) (hx : BitPoint K e o x) (hy : BitPoint K e o y) :
    Conjunction K e o x y z ↔ ((x=o ∨ y=o) ∧ z=o) ∨ (x=e ∧ y=e ∧ z=e) := by
  have p := d.spine
  have rx := hx.1
  have ry := hy.1
  constructor
  · rintro ⟨_,_,g⟩
    have prod := d.apply_iff.mp g
    rcases d.bit_points.mp hx with xo|xe
    · rw [xo] at prod
      exact .inl ⟨.inl xo,p.incidence.rays.single prod (p.times_zero_left ry)⟩
    rcases d.bit_points.mp hy with yo|ye
    · rw [yo] at prod
      exact .inl ⟨.inr yo,p.incidence.rays.single prod (p.times_zero_right rx)⟩
    rw [xe] at prod
    exact .inr ⟨xe,ye,(p.incidence.rays.single prod (p.unit_left ry)).trans ye⟩
  · intro h
    refine ⟨hx,hy,d.apply_iff.mpr ?_⟩
    rcases h with ⟨xo|yo,zo⟩|⟨xe,ye,ze⟩
    · rw [xo,zo]
      exact p.times_zero_left ry
    · rw [yo,zo]
      exact p.times_zero_right rx
    · rw [xe,ye,ze]
      exact p.unit_left (.inl rfl)

theorem Frame.disjunction (d : Frame K e f o) (hx : BitPoint K e o x) (hy : BitPoint K e o y) :
    Disjunction K e f o x y z ↔ (x=o ∧ y=o ∧ z=o) ∨ ((x=e ∨ y=e) ∧ z=e) := by
  have p := d.spine
  have m := Seed.moves p.incidence p.moves
  constructor
  · rintro ⟨_,_,_,_,plus,mul,sub⟩
    have s := shift_sum p plus
    have u := d.apply_iff.mp mul
    have v := shift_sum p sub
    rcases d.bit_points.mp hx with xo|xe
    · rw [xo] at s u
      rw [p.incidence.rays.single u (p.times_zero_left hy.1)] at v
      have zy := m.cancel p.origin v s
      rcases d.bit_points.mp hy with yo|ye
      · exact .inl ⟨xo,yo,zy.trans yo⟩
      · exact .inr ⟨.inr ye,zy.trans ye⟩
    · rw [xe] at s u
      rw [p.incidence.rays.single u (p.unit_left hy.1)] at v
      exact .inr ⟨.inl xe,m.cancel p.origin v (m.commute p.origin s)⟩
  · intro h
    obtain ⟨_,s⟩ := m.sum_exists p.origin hx.1 hy.1
    obtain ⟨_,u⟩ := p.product hx.1 hy.1
    refine ⟨hx,hy,_,_,(shift_iff p).mpr s,d.apply_iff.mpr u,(shift_iff p).mpr ?_⟩
    rcases h with ⟨xo,yo,zo⟩|⟨xe|ye,ze⟩
    · rw [xo] at u
      rw [xo,yo] at s
      rw [p.incidence.rays.single u (p.times_zero_left hy.1),zo]
      exact s
    · rw [xe] at s u
      rw [p.incidence.rays.single u (p.unit_left hy.1),ze]
      exact m.commute p.origin s
    · rw [ye] at s u
      rw [p.incidence.rays.single u (p.unit_right hx.1),ze]
      exact s

#print axioms Subtract
#print axioms Reciprocal
#print axioms StepMark
#print axioms Raise
#print axioms BitPoint
#print axioms Conjunction
#print axioms Disjunction
#print axioms Operations
#print axioms Frame.step_mark
#print axioms Frame.operations
#print axioms Sound.operations
#print axioms Sound.raise_value
#print axioms Frame.bit_points
#print axioms Frame.conjunction
#print axioms Frame.disjunction
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired
