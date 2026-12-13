import NativeFrameObservation

/-! Operations on observation tables without a chosen frame.
The proof compares every graph with the original through the decoded
incidence and the candidate tests. Neither orientation is chosen. -/
set_option genInjectivity false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation
open NativeIncidencePlane (Origin Radial Plus Difference Times Opposite Inverse Reciprocal
  Power Conjugate Numeral Bit Both EitherBit Pairing KernelGraph AddPoint)
variable {X : Type} {Q P : X → X → Prop} {D : Observation X} {e f i : X}
variable {K : X → X → X → Prop} {M : X → X → X → X → Prop}

namespace Transport
variable (r : Readback Q P e f)
include r

private theorem addPoint (x y z : X) : AddPoint Q e f x y z ↔ AddPoint P e f x y z :=
  exists_congr fun a => exists_congr fun b => exists_congr fun c => exists_congr fun d =>
    exists_congr fun u => exists_congr fun v =>
    and_congr (r.grid a b x) (and_congr (r.grid c d y)
      (and_congr (r.plus a c u) (and_congr (r.plus b d v) (r.grid u v z))))

private theorem scale (a x y : X) : Scale Q e f a x y ↔ Scale P e f a x y :=
  and_congr (r.line a) (exists_congr fun b => exists_congr fun c =>
    exists_congr fun u => exists_congr fun v =>
    and_congr (r.grid b c x) (and_congr (r.times a b u)
      (and_congr (r.times a c v) (r.grid u v y))))

private theorem phase (j x y : X) : PhaseTurn Q e f j x y ↔ PhaseTurn P e f j x y :=
  forall_congr' fun z => forall_congr' fun u => forall_congr' fun v =>
    imp_congr (r.pairing x z u) (imp_congr (r.pairing y z v) (r.times j u v))

private theorem row (x y : X) : SameRow Q x y ↔ SameRow P x y :=
  ⟨fun h z => (r.incidence x z).symm.trans ((h z).trans (r.incidence y z)),
    fun h z => (r.incidence x z).trans ((h z).trans (r.incidence y z).symm)⟩

private theorem action (S : X → X → Prop) : PairAction Q e f S ↔ PairAction P e f S :=
  ⟨fun h => ⟨h.total,h.onto,
    fun hx hy => h.respects ((row r _ _).mpr hx) ((row r _ _).mpr hy),
    fun sx sy z => (r.pairing _ _ z).symm.trans ((h.pairing sx sy z).trans (r.pairing _ _ z))⟩,
   fun h => ⟨h.total,h.onto,
    fun hx hy => h.respects ((row r _ _).mp hx) ((row r _ _).mp hy),
    fun sx sy z => (r.pairing _ _ z).trans ((h.pairing sx sy z).trans (r.pairing _ _ z).symm)⟩⟩

private theorem invariant (S : X → X → Prop) : PairInvariant Q e f S ↔ PairInvariant P e f S :=
  ⟨fun h T ht => h T ((action r T).mpr ht),fun h T ht => h T ((action r T).mp ht)⟩

private theorem selected (S : X → X → Prop) :
    SelectedMotion Q e f S ↔ SelectedMotion P e f S := by
  refine and_congr (and_congr (action r S) (invariant r S)) ?_
  have cycle : PeriodFour Q S ↔ PeriodFour P S := by
    constructor
    · rintro ⟨four,x,y,z,a,b,ne⟩
      exact ⟨fun _ _ _ _ _ j k l m => (row r _ _).mp (four _ _ _ _ _ j k l m),
        x,y,z,a,b,fun eq => ne ((row r z x).mpr eq)⟩
    · rintro ⟨four,x,y,z,a,b,ne⟩
      exact ⟨fun _ _ _ _ _ j k l m => (row r _ _).mpr (four _ _ _ _ _ j k l m),
        x,y,z,a,b,fun eq => ne ((row r z x).mp eq)⟩
  exact cycle

private theorem stroke (x y z : X) : Stroke Q e f x y z ↔ Stroke P e f x y z :=
  exists_congr fun t => and_congr (r.times x y t) (r.plus t z e)

private theorem pins (w : Nat → X) : Pins Q e f w ↔ Pins P e f w :=
  forall_congr' fun n => r.signals (w n)

private theorem draw (w : Nat → X) (p : Formula) (z : X) :
    p.Draw Q e f w z ↔ p.Draw P e f w z := by
  induction p generalizing z with
  | atom _ => exact Iff.rfl
  | nand _ _ l t =>
    exact exists_congr fun x => exists_congr fun y =>
      and_congr (l x) (and_congr (t y) (stroke r x y z))

private theorem forced (p : Formula) : Forced Q e f p ↔ Forced P e f p :=
  forall_congr' fun w => imp_congr (pins r w) (draw r w p e)

end Transport

def origin (D : Observation X) (x : X) : Prop :=
  D.Read fun _ _ => Origin D.edge x

def radial (D : Observation X) (x : X) : Prop :=
  D.Read fun e _ => Radial D.edge e x

def plus (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => Plus D.edge e f x y z

def difference (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => Difference D.edge e f x y z

def times (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => Times D.edge e f x y z

def opposite (D : Observation X) (x y : X) : Prop :=
  D.Read fun e f => Opposite D.edge e f x y

def inverse (D : Observation X) (x y : X) : Prop :=
  D.Read fun e f => Inverse D.edge e f x y

def reciprocal (D : Observation X) (x y : X) : Prop :=
  D.Read fun e f => Reciprocal D.edge e f x y

def power (D : Observation X) (x : X) (n : Nat) (z : X) : Prop :=
  D.Read fun e f => Power D.edge e f x n z

def conjugate (D : Observation X) (x y : X) : Prop :=
  D.Read fun e f => Conjugate D.edge e f x y

def norm (D : Observation X) (x y : X) : Prop :=
  D.Read fun e f => NormGraph D.edge e f x y

def numeral (D : Observation X) (n : Nat) (x : X) : Prop :=
  D.Read fun e f => Numeral D.edge e f n x

def bit (D : Observation X) (x : X) : Prop :=
  D.Read fun e _ => Bit D.edge e x

def idempotent (D : Observation X) (x : X) : Prop :=
  D.Read fun e f => Idempotent D.edge e f x

def both (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => Both D.edge e f x y z

def either (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => EitherBit D.edge e f x y z

def stroke (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => Stroke D.edge e f x y z

def pins (D : Observation X) (w : Nat → X) : Prop :=
  D.Read fun e f => Pins D.edge e f w

def draw (D : Observation X) (w : Nat → X) (p : Formula) (z : X) : Prop :=
  D.Read fun e f => p.Draw D.edge e f w z

def forced (D : Observation X) (p : Formula) : Prop :=
  D.Read fun e f => Forced D.edge e f p

def addPoint (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => AddPoint D.edge e f x y z

def scale (D : Observation X) (a x y : X) : Prop :=
  D.Read fun e f => Scale D.edge e f a x y

def pairing (D : Observation X) (x y z : X) : Prop :=
  D.Read fun e f => Pairing D.edge e f x y z

def signedForm (D : Observation X) (sign : Bool) (x y z : X) : Prop :=
  D.Read fun e f => SignedForm D.edge e f sign x y z

def denominator (D : Observation X) (sign : Bool) (x y z : X) : Prop :=
  D.Read fun e f => Denominator D.edge e f sign x y z

def kernel (D : Observation X) (sign : Bool) (x y z : X) : Prop :=
  D.Read fun e f => KernelGraph D.edge e f sign x y z

def domain (D : Observation X) (sign : Bool) (x y : X) : Prop :=
  D.Read fun e f => MetricDomain D.edge e f sign x y

def metric (D : Observation X) (sign : Bool) (x y q t : X) : Prop :=
  D.Read fun e f => Metric D.edge e f sign x y q t

def quadrance (D : Observation X) (sign : Bool) (x y z : X) : Prop :=
  D.Read fun e f => Quadrance D.edge e f sign x y z

def spread (D : Observation X) (sign : Bool) (x y z : X) : Prop :=
  D.Read fun e f => Spread D.edge e f sign x y z

def phase (D : Observation X) (a x y : X) : Prop :=
  D.Read fun e f => PhaseTurn D.edge e f a x y

def action (D : Observation X) (S : X → X → Prop) : Prop :=
  D.Read fun e f => PairAction D.edge e f S

def invariant (D : Observation X) (S : X → X → Prop) : Prop :=
  D.Read fun e f => PairInvariant D.edge e f S

def selected (D : Observation X) (S : X → X → Prop) : Prop :=
  D.Read fun e f => SelectedMotion D.edge e f S

structure Decoded (D : Observation X) (Q : X → X → Prop) (e f : X) : Prop where
  origin : ∀ x, D.origin x ↔ Origin Q x
  radial : ∀ x, D.radial x ↔ Radial Q e x
  plus : ∀ x y z, D.plus x y z ↔ Plus Q e f x y z
  difference : ∀ x y z, D.difference x y z ↔ Difference Q e f x y z
  times : ∀ x y z, D.times x y z ↔ Times Q e f x y z
  opposite : ∀ x y, D.opposite x y ↔ Opposite Q e f x y
  inverse : ∀ x y, D.inverse x y ↔ Inverse Q e f x y
  reciprocal : ∀ x y, D.reciprocal x y ↔ Reciprocal Q e f x y
  power : ∀ x n z, D.power x n z ↔ Power Q e f x n z
  conjugate : ∀ x y, D.conjugate x y ↔ Conjugate Q e f x y
  norm : ∀ x y, D.norm x y ↔ NormGraph Q e f x y
  numeral : ∀ n x, D.numeral n x ↔ Numeral Q e f n x
  bit : ∀ x, D.bit x ↔ Bit Q e x
  idempotent : ∀ x, D.idempotent x ↔ Idempotent Q e f x
  both : ∀ x y z, D.both x y z ↔ Both Q e f x y z
  either : ∀ x y z, D.either x y z ↔ EitherBit Q e f x y z
  stroke : ∀ x y z, D.stroke x y z ↔ Stroke Q e f x y z
  pins : ∀ w, D.pins w ↔ Pins Q e f w
  draw : ∀ w p z, D.draw w p z ↔ p.Draw Q e f w z
  forced : ∀ p, D.forced p ↔ Forced Q e f p
  addPoint : ∀ x y z, D.addPoint x y z ↔ AddPoint Q e f x y z
  scale : ∀ a x y, D.scale a x y ↔ Scale Q e f a x y
  pairing : ∀ x y z, D.pairing x y z ↔ Pairing Q e f x y z
  signedForm : ∀ sign x y z, D.signedForm sign x y z ↔ SignedForm Q e f sign x y z
  denominator : ∀ sign x y z, D.denominator sign x y z ↔ Denominator Q e f sign x y z
  kernel : ∀ sign x y z, D.kernel sign x y z ↔ KernelGraph Q e f sign x y z
  domain : ∀ sign x y, D.domain sign x y ↔ MetricDomain Q e f sign x y
  metric : ∀ sign x y q t, D.metric sign x y q t ↔ Metric Q e f sign x y q t
  quadrance : ∀ sign x y z, D.quadrance sign x y z ↔ Quadrance Q e f sign x y z
  spread : ∀ sign x y z, D.spread sign x y z ↔ Spread Q e f sign x y z
  phase : ∀ a x y, D.phase a x y ↔ PhaseTurn Q e f a x y
  action : ∀ S, D.action S ↔ PairAction Q e f S
  invariant : ∀ S, D.invariant S ↔ PairInvariant Q e f S
  selected : ∀ S, D.selected S ↔ SelectedMotion Q e f S

theorem decoded (bse : D.Based e f i) (r : Readback Q D.edge e f) : Decoded D Q e f := by
  let l : Relabel Q D.edge := ⟨id,fun eq => eq,fun x => ⟨x,rfl⟩,r.incidence⟩
  have fixed {T : X → X → Prop} {B : Prop} (via : B ↔ T e f)
      (agree : ∀ g, FrameAgreement D.edge e f g → (T e f ↔ T e g)) : D.Read T ↔ B :=
    (bse.interpret agree).trans via.symm
  exact {
    origin := fun x => fixed (r.zero x) (fun _ _ => Iff.rfl)
    radial := fun x => fixed (r.line x) (fun _ _ => Iff.rfl)
    plus := fun x y z => fixed (r.plus x y z) (fun _ h => h.plus x y z)
    difference := fun x y z => fixed (r.minus x y z) (fun _ h => h.difference x y z)
    times := fun x y z => fixed (r.times x y z) (fun _ h => h.times x y z)
    opposite := fun x y => fixed (l.opposite e f x y) (fun _ h => h.opposite x y)
    inverse := fun x y => fixed (r.inverse x y) (fun _ h => h.inverse x y)
    reciprocal := fun x y => fixed (l.reciprocal e f x y) (fun _ h => h.reciprocal x y)
    power := fun x n z => fixed (r.power x n z) (fun _ h => h.power x n z)
    conjugate := fun x y => fixed (r.star x y) (fun _ h => h.star x y)
    norm := fun x y => fixed (exists_congr fun t => and_congr (r.star x t) (r.times t x y))
      (fun _ h => h.norm x y)
    numeral := fun n x => fixed (l.numeral e f n x) (fun _ h => h.numeral n x)
    bit := fun x => fixed (or_congr (r.zero x) Iff.rfl) (fun _ _ => Iff.rfl)
    idempotent := fun x => fixed (r.signals x) (fun _ h => h.idempotent x)
    both := fun x y z => fixed (r.both x y z) (fun _ h => h.both x y z)
    either := fun x y z => fixed (r.either x y z) (fun _ h => h.either x y z)
    stroke := fun x y z => fixed (Transport.stroke r x y z) (fun _ h => h.stroke x y z)
    pins := fun w => fixed (Transport.pins r w) (fun _ h => h.pins w)
    draw := fun w p z => fixed (Transport.draw r w p z) (fun _ h => h.draw w p z)
    forced := fun p => fixed (Transport.forced r p) (fun _ h => h.forced p)
    addPoint := fun x y z =>
      (bse.agreement (fun _ h => auxiliary_add_point bse.joint h x y z)).1.trans
        (Transport.addPoint r x y z).symm
    scale := fun a x y =>
      (bse.agreement (fun _ h => auxiliary_scale bse.joint h a x y)).1.trans
        (Transport.scale r a x y).symm
    pairing := fun x y z => fixed (r.pairing x y z) (fun _ h => h.pairing x y z)
    signedForm := fun sign x y z => fixed (l.signedForm e f sign x y z)
      (fun _ h => h.signedForm sign x y z)
    denominator := fun sign x y z => fixed (l.denominator e f sign x y z)
      (fun _ h => h.denominator sign x y z)
    kernel := fun sign x y z => fixed (r.kernel sign x y z) (fun _ h => h.kernel sign x y z)
    domain := fun sign x y => fixed (r.domain sign x y) (fun _ h => h.domain sign x y)
    metric := fun sign x y q t => fixed (r.metric sign x y q t) (fun _ h => h.metric sign x y q t)
    quadrance := fun sign x y z => fixed (r.quadrance sign x y z) (fun _ h => h.quadrance sign x y z)
    spread := fun sign x y z => fixed (r.spread sign x y z) (fun _ h => h.spread sign x y z)
    phase := fun a x y => fixed (Transport.phase r a x y) (fun _ h => h.phase a x y)
    action := fun S => fixed (Transport.action r S) (fun _ h => h.action S)
    invariant := fun S => fixed (Transport.invariant r S) (fun _ h => h.invariant S)
    selected := fun S => fixed (Transport.selected r S) (fun _ h => h.selected S) }

theorem decoded_self (bse : D.Based e f i) : Decoded D D.edge e f :=
  decoded bse (readback e f (fun _ _ => Iff.rfl))

theorem cubic_decoded (h : RealizesKernel Q e f i K) : Decoded (cubic K) Q e f :=
  decoded (cubic_based h) h.read

theorem measured_decoded (h : RealizesMeasures Q e f i M) (all : AllDiagonals M) :
    Decoded (measured M) Q e f :=
  decoded (measured_based h all) (h.read all)

#print axioms Decoded
#print axioms decoded
#print axioms decoded_self
#print axioms cubic_decoded
#print axioms measured_decoded
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Observation
