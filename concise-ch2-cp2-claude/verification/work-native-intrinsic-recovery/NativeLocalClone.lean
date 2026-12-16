import NativeLocalFork

/-! Duplicate the diagonal corner of any genuine plane. Each copy has
the same incoming and outgoing edges. The equality alternative of
Radial can distinguish them, so lift radial witnesses relative to the
given endpoint. Axis points retain unique representatives. -/
set_option genInjectivity false
set_option maxHeartbeats 2100000
noncomputable section
namespace Concise.NativeIncidenceDiagram.Clone
open NativeIncidencePlane (Origin Radial Same Corner Grid Plus Times Opposite Conjugate AddPoint ChartMap)
open NativeCompletedScalarAlgebra
open NativeCauchyScalars (imag)
variable {X : Type} {Q : X → X → Prop} (C : ChartMap Q)

def collapse : Option X → X
  | none => C.D
  | some x => x

def relation (x y : Option X) := Q (collapse C x) (collapse C y)

local notation "π" => collapse C
local notation "R" => relation C
local notation "E" => some C.E
local notation "F" => some C.F
local notation "I" => some (C.axisPoint imag)
variable {a b c d x y z : Option X}

theorem origin : Origin R x ↔ Origin Q (π x) :=
  ⟨fun h y => h (some y),fun h y => h (π y)⟩

theorem radial (h : Radial R x y) : Radial Q (π x) (π y) :=
  h.elim (fun e => .inl (congrArg π e))
    (fun n => .inr (fun ⟨w,a,b⟩ => n ⟨some w,a,b⟩))

theorem lift_right {w : X} (h : Radial Q (π x) w) :
    ∃ y, π y=w ∧ Radial R x y := by
  cases h with
  | inl eq => exact ⟨x,eq,.inl rfl⟩
  | inr n => exact ⟨some w,rfl,.inr (fun ⟨z,a,b⟩ => n ⟨π z,a,b⟩)⟩

theorem lift_left {w : X} (h : Radial Q w (π x)) :
    ∃ y, π y=w ∧ Radial R y x := by
  cases h with
  | inl eq => exact ⟨x,eq.symm,.inl rfl⟩
  | inr n => exact ⟨some w,rfl,.inr (fun ⟨z,a,b⟩ => n ⟨π z,a,b⟩)⟩

theorem radial_some {u v : X} (h : Radial Q u v) : Radial R (some u) (some v) :=
  h.elim (fun e => .inl (congrArg some e))
    (fun n => .inr (fun ⟨w,a,b⟩ => n ⟨π w,a,b⟩))

theorem marked {u : X} (hu : u≠C.D) : Radial R (some u) x ↔ Radial Q u (π x) := by
  refine ⟨radial C,fun h => ?_⟩
  cases x with
  | some _ => exact radial_some C h
  | none =>
    exact h.elim (fun e => False.elim (hu e))
      (fun n => .inr (fun ⟨w,a,b⟩ => n ⟨π w,a,b⟩))

theorem axis : Radial R E x ↔ Radial Q C.E (π x) :=
  marked C (fun eq => zero_ne_one ((C.xy_iff 1 0 1 1).mp eq).2)

theorem vertical : Radial R F x ↔ Radial Q C.F (π x) :=
  marked C (fun eq => zero_ne_one ((C.xy_iff 0 1 1 1).mp eq).1)

theorem axis_unique (hx : Radial Q C.E (π x)) : x=some (π x) := by
  cases x with
  | some _ => rfl
  | none =>
    obtain ⟨a,eq⟩ := (C.axis C.D).mp hx
    exact False.elim (zero_ne_one ((C.xy_iff 1 1 a 0).mp eq).2.symm)

theorem axis_inj (hx : Radial Q C.E (π x)) (eq : π x=π y) : x=y :=
  (axis_unique C hx).trans ((congrArg some eq).trans (axis_unique C (eq ▸ hx)).symm)

theorem same : Same R a x y ↔ Same Q (π a) (π x) (π y) := by
  constructor
  · intro h w hw
    obtain ⟨v,rfl,hv⟩ := lift_right C hw
    exact h v hv
  · exact fun h w hw => h _ (radial C hw)

theorem corner : Corner R E F d ↔ Corner Q C.E C.F (π d) :=
  and_congr (same C) (same C)

theorem grid : Grid R E F a b x ↔ Grid Q C.E C.F (π a) (π b) (π x) := by
  constructor
  · rintro ⟨ha,hb,hax,k,w,hk,hw,hbw,hxw⟩
    exact ⟨(axis C).mp ha,(axis C).mp hb,(same C).mp hax,π k,π w,
      (corner C).mp hk,radial C hw,(same C).mp hbw,(same C).mp hxw⟩
  · rintro ⟨ha,hb,hax,k,w,hk,hw,hbw,hxw⟩
    exact ⟨(axis C).mpr ha,(axis C).mpr hb,(same C).mpr hax,some k,some w,
      (corner C).mpr hk,radial_some C hw,(same C).mpr hbw,(same C).mpr hxw⟩

theorem plus : Plus R E F a b c ↔ Plus Q C.E C.F (π a) (π b) (π c) := by
  constructor
  · rintro ⟨hc,x,k,hx,hk,hs⟩
    exact ⟨(axis C).mp hc,π x,π k,(grid C).mp hx,(corner C).mp hk,(same C).mp hs⟩
  · rintro ⟨hc,x,k,hx,hk,hs⟩
    exact ⟨(axis C).mpr hc,some x,some k,(grid C).mpr hx,(corner C).mpr hk,(same C).mpr hs⟩

theorem times : Times R E F a b c ↔ Times Q C.E C.F (π a) (π b) (π c) := by
  constructor
  · rintro ⟨x,w,hx,hw,hr⟩
    exact ⟨π x,π w,(grid C).mp hx,(grid C).mp hw,radial C hr⟩
  · rintro ⟨x,w,hx,hw,hr⟩
    exact ⟨some x,some w,(grid C).mpr hx,(grid C).mpr hw,radial_some C hr⟩

theorem opposite : Opposite R E F a b ↔ Opposite Q C.E C.F (π a) (π b) := by
  constructor
  · rintro ⟨x,hx,hp⟩
    exact ⟨π x,(origin C).mp hx,(plus C).mp hp⟩
  · rintro ⟨x,hx,hp⟩
    exact ⟨some x,(origin C).mpr hx,(plus C).mpr hp⟩

#print axioms grid
#print axioms plus
#print axioms times
#print axioms opposite
end Concise.NativeIncidenceDiagram.Clone
