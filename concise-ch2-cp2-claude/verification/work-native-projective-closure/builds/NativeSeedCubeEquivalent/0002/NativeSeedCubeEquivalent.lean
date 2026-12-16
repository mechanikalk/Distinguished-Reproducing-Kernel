import NativeSeedCubeNegative
import NativeSeedPower

/-! Agreement on each incidence transfers every intrinsic operation,
including the recursor on marks. No identification of predicates or
choice of functions is required. -/
set_option genInjectivity false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed
open NativeIncidencePlane (Origin Radial Plus Times Pairing AddPoint Same)
open PencilMoves (zero_axis product_axis signed_axis gram_axis)
variable {X : Type} {Q : X → X → Prop} {e f i o x y z w a b c d u v k t : X} {s : Bool}

variable {R : X → X → Prop} {T : X → X → X → Prop} {D : X → X → Prop}

def Equivalent (Q R : X → X → Prop) := ∀ x y, Q x y ↔ R x y

universe v₀
namespace Equivalent
private theorem compare_iff {A B C D : Prop} (left : A ↔ B) (right : C ↔ D) :
    (A ↔ C) ↔ (B ↔ D) :=
  ⟨fun h => left.symm.trans (h.trans right),fun h => left.trans (h.trans right.symm)⟩

variable (g : Equivalent Q R)
include g

theorem reverse : Equivalent R Q := fun _ _ => (g _ _).symm

theorem origin (x : X) : Origin Q x ↔ Origin R x :=
  forall_congr' fun y => not_congr (g x y)

theorem radial (k x : X) : Radial Q k x ↔ Radial R k x :=
  or_congr Iff.rfl (not_congr (exists_congr fun y => and_congr (g k y) (g x y)))

theorem same (k x y : X) : Same Q k x y ↔ Same R k x y :=
  forall_congr' fun w => imp_congr (g.radial k w) (compare_iff (g x w) (g y w))

theorem row (x y : X) : SameRow Q x y ↔ SameRow R x y :=
  forall_congr' fun t => compare_iff (g x t) (g y t)

private theorem carry_sum (h : ProbeSum Q T) : ProbeSum R T :=
  ⟨h.total,fun zero => h.zero ((g.origin _).mpr zero),fun nk left right f k =>
    (g.same _ _ _).mp (h.compatible (fun zero => nk ((g.origin _).mp zero))
      ((g.same _ _ _).mpr left) ((g.same _ _ _).mpr right) f k)⟩

theorem sum (x y z : X) : IntrinsicSum Q x y z ↔ IntrinsicSum R x y z :=
  exists_congr fun _ => and_congr ⟨g.carry_sum,g.reverse.carry_sum⟩ Iff.rfl

private theorem carry_dilation (h : Dilation Q D) : Dilation R D :=
  ⟨h.total,fun d => (g.radial _ _).mp (h.ray d),fun nk same f k =>
    (g.same _ _ _).mp (h.compatible (fun zero => nk ((g.origin _).mp zero))
      ((g.same _ _ _).mpr same) f k)⟩

theorem dilation (D : X → X → Prop) : Dilation Q D ↔ Dilation R D :=
  ⟨g.carry_dilation,g.reverse.carry_dilation⟩

theorem plus (e x y z : X) : Projective.plus Q e x y z ↔ Projective.plus R e x y z :=
  and_congr (g.radial e x) (and_congr (g.radial e y)
    (and_congr (g.radial e z) (g.sum x y z)))

theorem times (e x y z : X) : Projective.times Q e x y z ↔ Projective.times R e x y z :=
  and_congr (g.radial e x) (and_congr (g.radial e y) (and_congr (g.radial e z)
    (exists_congr fun d => and_congr (g.dilation d) Iff.rfl)))

theorem scale (e a x y : X) : ProjectiveScale Q e a x y ↔ ProjectiveScale R e a x y :=
  and_congr (g.radial e a) (exists_congr fun d => exists_congr fun w =>
    and_congr (g.dilation d) (and_congr Iff.rfl (and_congr Iff.rfl (g.row w y))))

theorem pairing (e x y z : X) : Projective.pairing Q e x y z ↔ Projective.pairing R e x y z :=
  and_congr (g.radial e z) (forall_congr' fun s => forall_congr' fun v =>
    imp_congr (g.scale e s y v) (compare_iff (g z s) (g x v)))

theorem minus (e x y z : X) : Projective.minus Q e x y z ↔ Projective.minus R e x y z :=
  g.plus e y z x

theorem opposite (e x y : X) : Projective.opposite Q e x y ↔ Projective.opposite R e x y :=
  exists_congr fun o => and_congr (g.origin o) (g.plus e x y o)

theorem star (e x y : X) : Projective.star Q e x y ↔ Projective.star R e x y :=
  and_congr (g.radial e x) (and_congr (g.radial e y)
    (forall_congr' fun w => imp_congr (g.radial e w)
      (compare_iff (g w x) (exists_congr fun c =>
        and_congr (g.times e w y c) (g.opposite e e c)))))

theorem inverse (e x y : X) : Projective.inverse Q e x y ↔ Projective.inverse R e x y :=
  g.times e x y e

theorem bit (e x : X) : Projective.bit Q e x ↔ Projective.bit R e x := g.times e x x x

theorem both (e x y z : X) : Projective.both Q e x y z ↔ Projective.both R e x y z :=
  and_congr (g.bit e x) (and_congr (g.bit e y) (g.times e x y z))

theorem either (e x y z : X) : Projective.either Q e x y z ↔ Projective.either R e x y z :=
  and_congr (g.bit e x) (and_congr (g.bit e y) (exists_congr fun a =>
    exists_congr fun b => and_congr (g.plus e x y a)
      (and_congr (g.times e x y b) (g.minus e a b z))))

theorem mark (e x : X) : Projective.Mark Q e x ↔ Projective.Mark R e x :=
  ⟨fun m S start step => m S (fun _ h => start _ ((g.origin _).mp h))
      (fun _ _ h s => step _ _ h ((g.plus _ _ _ _).mp s)),
    fun m S start step => m S (fun _ h => start _ ((g.origin _).mpr h))
      (fun _ _ h s => step _ _ h ((g.plus _ _ _ _).mpr s))⟩

theorem recursion {Y : Sort v₀} {A B : X → Y → Y → Prop}
    (h : ∀ t a b, A t a b ↔ B t a b) (e : X) (init : Y) (x : X) (a : Y) :
    Projective.RecGraph Q e init A x a ↔ Projective.RecGraph R e init B x a :=
  ⟨fun m S start step => m S (fun _ h => start _ ((g.origin _).mp h))
      (fun _ _ _ _ k s t => step _ _ _ _ k ((g.plus _ _ _ _).mp s) ((h _ _ _).mp t)),
    fun m S start step => m S (fun _ h => start _ ((g.origin _).mpr h))
      (fun _ _ _ _ k s t => step _ _ _ _ k ((g.plus _ _ _ _).mpr s) ((h _ _ _).mpr t))⟩

theorem exponent (e a x z : X) :
    Projective.exponent Q e a x z ↔ Projective.exponent R e a x z :=
  and_congr (g.radial e a) (g.recursion (fun _ u v => g.times e u a v) e e x z)

theorem form (e : X) (s : Bool) (x y z : X) :
    Projective.form Q e s x y z ↔ Projective.form R e s x y z := by
  refine exists_congr fun a => and_congr (g.pairing e x y a) ?_
  cases s
  · exact g.minus e e a z
  · exact g.plus e e a z

theorem denom (e : X) (s : Bool) (x y z : X) :
    Projective.denom Q e s x y z ↔ Projective.denom R e s x y z :=
  exists_congr fun a => and_congr (g.form e s x x a)
    (exists_congr fun b => and_congr (g.form e s y y b) (g.times e a b z))

theorem domain (e : X) (s : Bool) (x y : X) :
    Projective.domain Q e s x y ↔ Projective.domain R e s x y :=
  exists_congr fun d => and_congr (g.denom e s x y d) (not_congr (g.origin d))

theorem metric (e : X) (s : Bool) (x y q t : X) :
    Projective.metric Q e s x y q t ↔ Projective.metric R e s x y q t :=
  exists_congr fun d => and_congr (g.denom e s x y d)
    (exists_congr fun r => and_congr (g.inverse e d r)
    (exists_congr fun u => and_congr (g.form e s x y u)
    (exists_congr fun v => and_congr (g.star e u v)
    (exists_congr fun c => and_congr (g.times e u v c)
      (and_congr (g.times e c r t) (g.minus e e t q))))))

theorem quadrance (e : X) (s : Bool) (x y z : X) :
    Projective.quadrance Q e s x y z ↔ Projective.quadrance R e s x y z :=
  exists_congr fun t => g.metric e s x y z t

theorem spread (e : X) (s : Bool) (x y z : X) :
    Projective.spread Q e s x y z ↔ Projective.spread R e s x y z :=
  exists_congr fun q => g.metric e s x y q z

theorem cube (e x z : X) : Cube Q e x z ↔ Cube R e x z :=
  exists_congr fun a => and_congr (g.times e x x a) (g.times e a x z)

theorem dual (e : X) (s : Bool) (x y z : X) : Dual Q e s x y z ↔ Dual R e s x y z := by
  refine exists_congr fun a => and_congr (g.form e s x y a) ?_
  cases s
  · exact exists_congr fun d => and_congr (g.cube e a d)
      (or_congr (and_congr (g.origin d) (g.origin z)) (g.inverse e d z))
  · exact g.cube e a z

#print axioms Equivalent
#print axioms plus
#print axioms times
#print axioms minus
#print axioms star
#print axioms inverse
#print axioms both
#print axioms either
#print axioms exponent
#print axioms metric
#print axioms quadrance
#print axioms spread
#print axioms dual
end Equivalent
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed

