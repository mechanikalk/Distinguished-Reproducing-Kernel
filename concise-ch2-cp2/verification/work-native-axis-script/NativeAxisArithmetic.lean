import NativeAxisRecursion

/-! The unit step fixes addition. Repeating that addition fixes
multiplication. Both graphs agree with the incidence drawings on the
marks. In the simultaneous equations the multiplication step uses the
candidate addition relation itself. -/
set_option genInjectivity false
set_option maxHeartbeats 3000000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
variable {X : Type} {Q : X → X → Prop} {e f i o a x z : X}
variable {step : X → X → X → Prop} {R S : X → X → Prop}

/-- Once one solution is known, induction identifies it with the
generated graph without needing general properties of successor. -/
theorem Equations.graph (g : Equations Q e f a step R) (x z : X) :
    R x z ↔ RecGraph Q e f a step x z := by
  constructor
  · intro k
    refine (g.domain x z k).induction
      (fun y => ∀ w, R y w → RecGraph Q e f a step y w) ?_ ?_ z k
    · intro y hy w hw
      obtain rfl := (g.zero y hy w).mp hw
      exact RecGraph.zero hy
    · intro u v m prev s w hw
      obtain ⟨b,hb,t⟩ := (g.next u v m s w).mp hw
      exact (prev b hb).next s t
  · intro k
    exact k.induction R (fun _ ho => (g.zero _ ho _).mpr rfl)
      (fun _ _ _ _ old ih s t => (g.next _ _ old.mark s _).mpr ⟨_,ih,t⟩)

theorem Equations.unique_iff (g : Equations Q e f a step R) :
    Equations Q e f a step S ↔ ∀ x z, S x z ↔ R x z := by
  refine ⟨fun k x z => (k.graph x z).trans (g.graph x z).symm,?_⟩
  intro eq
  refine ⟨fun u v k => g.domain u v ((eq u v).mp k),
    fun u hu v => (eq u v).trans (g.zero u hu v),?_⟩
  intro u v m s b
  apply (eq v b).trans
  apply (g.next u v m s b).trans
  exact ⟨fun ⟨c,k,t⟩ => ⟨c,(eq u c).mpr k,t⟩,fun ⟨c,k,t⟩ => ⟨c,(eq u c).mp k,t⟩⟩

def MarkPlus (Q : X → X → Prop) (e f a x z : X) :=
  Mark Q e f x ∧ Plus Q e f a x z

def MarkTimes (Q : X → X → Prop) (e f a x z : X) :=
  Mark Q e f x ∧ Times Q e f a x z

def Arithmetic (Q : X → X → Prop) (e f o : X) (A M : X → X → X → Prop) :=
  (∀ a, Mark Q e f a → Equations Q e f a (fun _ b c => Plus Q e f b e c) (A a)) ∧
  (∀ a, Mark Q e f a → Equations Q e f o (fun _ b c => A b a c) (M a))

variable (p : PencilMoves Q e f) (r : Reflection Q e f i) (pr : Projection Q e f)
variable (ho : Origin Q o)
include p ho

theorem plus_equations (ha : Radial Q e a) :
    Equations Q e f a (fun _ b c => Plus Q e f b e c) (MarkPlus Q e f a) := by
  refine ⟨fun _ _ g => g.1,?_,?_⟩
  · intro y hy z
    exact ⟨fun g => p.single ho g.2 (p.plus_zero ha hy),
      fun eq => ⟨Mark.zero hy,eq.symm ▸ p.plus_zero ha hy⟩⟩
  · intro x y m inc z
    constructor
    · intro g
      obtain ⟨b,old⟩ := p.sum_exists ho ha m.radial
      obtain ⟨c,s⟩ := p.sum_exists ho old.1 (.inl rfl)
      exact ⟨b,⟨m,old⟩,p.single ho (p.transport ho old inc s) g.2 ▸ s⟩
    · rintro ⟨_,old,s⟩
      exact ⟨m.step inc,p.transport ho old.2 inc s⟩

theorem plus_rec (ha : Radial Q e a) (m : Mark Q e f x) :
    Plus Q e f a x z ↔ RecGraph Q e f a (fun _ b c => Plus Q e f b e c) x z :=
  Iff.trans ⟨fun s => ⟨m,s⟩,And.right⟩ ((plus_equations p ho ha).graph x z)

theorem plus_mark (ma : Mark Q e f a) (m : Mark Q e f x) (s : Plus Q e f a x z) :
    Mark Q e f z :=
  (plus_rec p ho ma.radial m).mp s (fun _ b => Mark Q e f b)
    (fun _ _ => ma) (fun _ _ _ _ prev _ t => prev.step t)

include r pr

theorem times_equations (ha : Radial Q e a) :
    Equations Q e f o (fun _ b c => Plus Q e f b a c) (MarkTimes Q e f a) := by
  refine ⟨fun _ _ g => g.1,?_,?_⟩
  · intro y hy z
    have zero : Times Q e f a y o :=
      ⟨a,e,p.on_axis ha ho,p.on_axis (.inl rfl) hy,ha⟩
    exact ⟨fun g => (p.full_rays r pr).single g.2 zero,
      fun eq => ⟨Mark.zero hy,eq.symm ▸ zero⟩⟩
  · intro x y m inc z
    constructor
    · intro g
      obtain ⟨b,old⟩ := p.product_exists r pr ha m.radial
      obtain ⟨c,s⟩ := p.sum_exists ho (PencilMoves.product_axis old) ha
      have t := p.transport_ray ho inc (p.commute ho s) old
      exact ⟨b,⟨m,old⟩,(p.full_rays r pr).single t g.2 ▸ s⟩
    · rintro ⟨_,old,s⟩
      exact ⟨m.step inc,p.transport_ray ho inc (p.commute ho s) old.2⟩

theorem times_rec (ha : Radial Q e a) (m : Mark Q e f x) :
    Times Q e f a x z ↔ RecGraph Q e f o (fun _ b c => Plus Q e f b a c) x z :=
  Iff.trans ⟨fun t => ⟨m,t⟩,And.right⟩ ((times_equations p r pr ho ha).graph x z)

theorem times_mark (ma : Mark Q e f a) (m : Mark Q e f x) (t : Times Q e f a x z) :
    Mark Q e f z :=
  (times_rec p r pr ho ma.radial m).mp t (fun _ b => Mark Q e f b)
    (fun _ _ => Mark.zero ho) (fun _ _ _ _ prev _ s => plus_mark p ho prev ma s)

variable {A M : X → X → X → Prop}

private theorem times_via_add
    (add : ∀ a, Mark Q e f a → ∀ x z, A a x z ↔ MarkPlus Q e f a x z)
    (ma : Mark Q e f a) :
    Equations Q e f o (fun _ b c => A b a c) (MarkTimes Q e f a) := by
  have eq := times_equations p r pr ho ma.radial
  refine ⟨eq.domain,eq.zero,?_⟩
  intro x y m s z
  apply (eq.next x y m s z).trans
  constructor
  · rintro ⟨b,old,t⟩
    exact ⟨b,old,(add b (times_mark p r pr ho ma m old.2) a z).mpr ⟨ma,t⟩⟩
  · rintro ⟨b,old,t⟩
    exact ⟨b,old,((add b (times_mark p r pr ho ma m old.2) a z).mp t).2⟩

theorem arithmetic_iff :
    Arithmetic Q e f o A M ↔
      ∀ a, Mark Q e f a → ∀ x z, (A a x z ↔ MarkPlus Q e f a x z) ∧
        (M a x z ↔ MarkTimes Q e f a x z) := by
  constructor
  · rintro ⟨add,mul⟩
    have plus := fun a (ma : Mark Q e f a) =>
      (plus_equations p ho ma.radial).unique_iff.mp (add a ma)
    intro a ma x z
    exact ⟨plus a ma x z,(times_via_add p r pr ho plus ma).unique_iff.mp (mul a ma) x z⟩
  · intro agree
    have plus := fun a (ma : Mark Q e f a) x z => (agree a ma x z).1
    exact ⟨fun a ma => (plus_equations p ho ma.radial).unique_iff.mpr (plus a ma),
      fun a ma => (times_via_add p r pr ho plus ma).unique_iff.mpr (fun x z => (agree a ma x z).2)⟩

theorem arithmetic : Arithmetic Q e f o (MarkPlus Q e f) (MarkTimes Q e f) :=
  (arithmetic_iff p r pr ho).mpr (fun _ _ _ _ => ⟨Iff.rfl,Iff.rfl⟩)

theorem arithmetic_values (ma : Mark Q e f a) (m : Mark Q e f x) :
    (∃ b, Mark Q e f b ∧ Plus Q e f a x b ∧ ∀ c, Plus Q e f a x c → c=b) ∧
    (∃ b, Mark Q e f b ∧ Times Q e f a x b ∧ ∀ c, Times Q e f a x c → c=b) := by
  obtain ⟨u,s⟩ := p.sum_exists ho ma.radial m.radial
  obtain ⟨v,t⟩ := p.product_exists r pr ma.radial m.radial
  exact ⟨⟨u,plus_mark p ho ma m s,s,fun _ k => p.single ho k s⟩,
    ⟨v,times_mark p r pr ho ma m t,t,fun _ k => (p.full_rays r pr).single k t⟩⟩

#print axioms Equations.graph
#print axioms Equations.unique_iff
#print axioms plus_equations
#print axioms plus_rec
#print axioms plus_mark
#print axioms times_equations
#print axioms times_rec
#print axioms times_mark
#print axioms times_via_add
#print axioms arithmetic_iff
#print axioms arithmetic
#print axioms arithmetic_values
end Concise.NativeIncidenceDiagram.LocalBook.Axis
