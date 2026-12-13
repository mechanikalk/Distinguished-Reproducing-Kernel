import NativeAxisMarks

/-! Recursion along successive unit drawings. A graph is generated
by its initial value and its local transitions. Any graph solving
the same equations agrees pointwise, even if a transition has several
possible outputs. For total functional steps the graph gives a unique
value on every mark. Multiplication gives powers with marked exponents. -/
set_option genInjectivity false
set_option maxHeartbeats 2800000
namespace Concise.NativeIncidenceDiagram.LocalBook.Axis
open NativeIncidencePlane (Origin Radial Plus Times)
universe u
variable {X : Type} {Q : X → X → Prop} {e f i o x y z : X}
variable {Y : Sort u} {init a b : Y} {step : X → Y → Y → Prop} {allowed : Y → Prop}

def RecGraph (Q : X → X → Prop) (e f : X) (init : Y) (step : X → Y → Y → Prop)
    (x : X) (a : Y) : Prop :=
  ∀ R : X → Y → Prop,
    (∀ o, Origin Q o → R o init) →
    (∀ x y a b, R x a → Plus Q e f x e y → step x a b → R y b) → R x a

structure Equations (Q : X → X → Prop) (e f : X) (init : Y) (step : X → Y → Y → Prop)
    (R : X → Y → Prop) : Prop where
  domain : ∀ x a, R x a → Mark Q e f x
  zero : ∀ o, Origin Q o → ∀ a, R o a ↔ a=init
  next : ∀ x y, Mark Q e f x → Plus Q e f x e y → ∀ b, R y b ↔ ∃ a, R x a ∧ step x a b

def TotalStep (Q : X → X → Prop) (e f : X) (allowed : Y → Prop) (step : X → Y → Y → Prop) :=
  ∀ x, Mark Q e f x → ∀ a, allowed a → ∃ b, allowed b ∧ step x a b ∧ ∀ c, step x a c → c=b

namespace RecGraph

theorem zero (g : Origin Q o) : RecGraph Q e f init step o init :=
  fun _ start _ => start _ g

theorem next (g : RecGraph Q e f init step x a) (s : Plus Q e f x e y)
    (k : step x a b) : RecGraph Q e f init step y b :=
  fun R start move => move _ _ _ _ (g R start move) s k

theorem mark (g : RecGraph Q e f init step x a) : Mark Q e f x :=
  g (fun t _ => Mark Q e f t) (fun _ h => Mark.zero h) (fun _ _ _ _ m s _ => m.step s)

theorem induction (g : RecGraph Q e f init step x a) (P : X → Y → Prop)
    (start : ∀ o, Origin Q o → P o init)
    (move : ∀ x y a b, RecGraph Q e f init step x a → P x a → Plus Q e f x e y →
      step x a b → P y b) : P x a :=
  (g (fun t c => RecGraph Q e f init step t c ∧ P t c)
    (fun _ h => ⟨zero h,start _ h⟩)
    (fun _ _ _ _ prev s k => ⟨prev.1.next s k,move _ _ _ _ prev.1 prev.2 s k⟩)).2

theorem cases (g : RecGraph Q e f init step x a) :
    (Origin Q x ∧ a=init) ∨
    ∃ y b, RecGraph Q e f init step y b ∧ Plus Q e f y e x ∧ step y b a :=
  g.induction (fun t c => (Origin Q t ∧ c=init) ∨
    ∃ y b, RecGraph Q e f init step y b ∧ Plus Q e f y e t ∧ step y b c)
    (fun _ h => .inl ⟨h,rfl⟩) (fun _ _ _ _ prev _ s k => .inr ⟨_,_,prev,s,k⟩)

variable (h : Three Q e f i)
include h

theorem zero_iff (g : Origin Q o) : RecGraph Q e f init step o a ↔ a=init := by
  refine ⟨fun p => ?_,fun eq => eq.symm ▸ zero g⟩
  rcases p.cases with k|⟨_,_,prev,s,_⟩
  · exact k.2
  · exact False.elim (prev.mark.nonzero h s g)

theorem next_iff (m : Mark Q e f x) (s : Plus Q e f x e y) :
    RecGraph Q e f init step y b ↔ ∃ a, RecGraph Q e f init step x a ∧ step x a b := by
  refine ⟨fun g => ?_,fun ⟨_,p,k⟩ => p.next s k⟩
  rcases g.cases with hz|⟨_,_,prev,t,k⟩
  · exact False.elim (m.nonzero h s hz.1)
  · obtain ⟨_,p,r,_,_⟩ := h.ground
    obtain ⟨_,ho⟩ := r.origin
    obtain rfl := p.cancel ho (p.commute ho t) (p.commute ho s)
    exact ⟨_,prev,k⟩

theorem equations : Equations Q e f init step (RecGraph Q e f init step) :=
  ⟨fun _ _ g => g.mark,fun _ ho _ => zero_iff h ho,fun _ _ m s _ => next_iff h m s⟩

theorem solution_iff {R : X → Y → Prop} :
    Equations Q e f init step R ↔ ∀ x a, R x a ↔ RecGraph Q e f init step x a := by
  constructor
  · intro sol t v
    constructor
    · intro p
      refine (sol.domain t v p).induction
        (fun x => ∀ a, R x a → RecGraph Q e f init step x a) ?_ ?_ v p
      · exact fun o ho _ g => (zero_iff h ho).mpr ((sol.zero o ho _).mp g)
      · intro x y m ih s b g
        obtain ⟨a,prev,k⟩ := (sol.next x y m s b).mp g
        exact (ih a prev).next s k
    · intro g
      exact g.induction R (fun _ ho => (sol.zero _ ho _).mpr rfl)
        (fun _ _ _ _ prev ih s k => (sol.next _ _ prev.mark s _).mpr ⟨_,ih,k⟩)
  · intro eq
    refine ⟨fun _ _ g => ((eq _ _).mp g).mark,
      fun _ ho _ => (eq _ _).trans (zero_iff h ho),?_⟩
    intro x y m s b
    apply (eq y b).trans
    apply (next_iff h m s).trans
    exact ⟨fun ⟨a,g,k⟩ => ⟨a,(eq x a).mpr g,k⟩,fun ⟨a,g,k⟩ => ⟨a,(eq x a).mp g,k⟩⟩

theorem value (start : allowed init) (move : TotalStep Q e f allowed step)
    (m : Mark Q e f x) : ∃ a, allowed a ∧ RecGraph Q e f init step x a ∧
      ∀ b, RecGraph Q e f init step x b → b=a := by
  refine m.induction (fun t => ∃ a, allowed a ∧ RecGraph Q e f init step t a ∧
    ∀ b, RecGraph Q e f init step t b → b=a) ?_ ?_
  · exact fun o ho => ⟨init,start,zero ho,fun _ => (zero_iff h ho).mp⟩
  · rintro x y mk ⟨a,ha,prev,uniq⟩ s
    obtain ⟨b,hb,k,single⟩ := move x mk a ha
    refine ⟨b,hb,prev.next s k,fun c g => ?_⟩
    obtain ⟨d,rec,act⟩ := (next_iff h mk s).mp g
    exact single c (uniq d rec ▸ act)

theorem recursion (start : allowed init) (move : TotalStep Q e f allowed step) :
    ∃ R : X → Y → Prop, Equations Q e f init step R ∧
      (∀ x, Mark Q e f x → ∃ a, allowed a ∧ R x a ∧ ∀ b, R x b → b=a) ∧
      ∀ S, Equations Q e f init step S → ∀ x a, S x a ↔ R x a :=
  ⟨_,equations h,fun _ => value h start move,fun _ => (solution_iff h).mp⟩

end RecGraph

def MarkPower (Q : X → X → Prop) (e f base x z : X) : Prop :=
  Radial Q e base ∧ RecGraph Q e f e (fun _ a b => Times Q e f a base b) x z

namespace MarkPower
variable {base : X} (h : Three Q e f i)
include h

theorem zero_iff (g : Origin Q o) :
    MarkPower Q e f base o z ↔ Radial Q e base ∧ z=e :=
  and_congr Iff.rfl (RecGraph.zero_iff h g)

theorem next_iff (m : Mark Q e f x) (s : Plus Q e f x e y) :
    MarkPower Q e f base y z ↔ ∃ w, MarkPower Q e f base x w ∧ Times Q e f w base z := by
  constructor
  · rintro ⟨r,t⟩
    obtain ⟨w,g,p⟩ := (RecGraph.next_iff h m s).mp t
    exact ⟨w,⟨r,g⟩,p⟩
  · rintro ⟨w,⟨r,t⟩,p⟩
    exact ⟨r,t.next s p⟩

theorem value (rbase : Radial Q e base) (m : Mark Q e f x) :
    AxisValue Q e (MarkPower Q e f base x) := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  have move : TotalStep Q e f (Radial Q e) (fun _ a b => Times Q e f a base b) := by
    intro _ _ a ha
    obtain ⟨b,mul⟩ := p.product_exists r s ha rbase
    exact ⟨b,PencilMoves.product_axis mul,mul,fun _ g => (p.full_rays r s).single g mul⟩
  obtain ⟨b,hb,g,single⟩ :=
    RecGraph.value h (allowed:=Radial Q e) (init:=e) (.inl rfl) move m
  exact ⟨b,hb,⟨rbase,g⟩,fun _ t => single _ t.2⟩

theorem solution_iff (rbase : Radial Q e base) {R : X → X → Prop} :
    Equations Q e f e (fun _ a b => Times Q e f a base b) R ↔
      ∀ x z, R x z ↔ MarkPower Q e f base x z := by
  apply (RecGraph.solution_iff h).trans
  exact ⟨fun eq x z => (eq x z).trans ⟨fun g => ⟨rbase,g⟩,And.right⟩,
    fun eq x z => (eq x z).trans ⟨And.right,fun g => ⟨rbase,g⟩⟩⟩

omit h in
theorem radial (g : MarkPower Q e f base x z) : Radial Q e z :=
  g.2 (fun _ a => Radial Q e a) (fun _ _ => .inl rfl)
    (fun _ _ _ _ _ _ t => PencilMoves.product_axis t)

theorem first (rbase : Radial Q e base) : MarkPower Q e f base e z ↔ z=base := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨o,ho⟩ := r.origin
  have inc := p.commute ho (p.plus_zero (.inl rfl) ho)
  apply (next_iff h (Mark.zero ho) inc).trans
  constructor
  · rintro ⟨w,g,m⟩
    obtain rfl := ((zero_iff h ho).mp g).2
    exact (p.full_rays r s).single m (p.one_times rbase)
  · intro eq
    exact ⟨e,⟨rbase,RecGraph.zero ho⟩,eq.symm ▸ p.one_times rbase⟩

theorem add {u v w : X} (gx : MarkPower Q e f base x u) (gy : MarkPower Q e f base y v)
    (s : Plus Q e f x y z) (mul : Times Q e f u v w) : MarkPower Q e f base z w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  refine gy.2.induction (fun t a => ∀ d b, Plus Q e f x t d → Times Q e f u a b →
    MarkPower Q e f base d b) ?_ ?_ z w s mul
  · intro t ht d b sum prod
    have eq := p.single ho (p.plus_zero gx.2.mark.radial ht) sum
    have id := (p.full_rays r pr).single (p.times_one r gx.radial) prod
    exact eq ▸ id ▸ gx
  · intro j k a b prev ih inc times d c sum prod
    obtain ⟨_,old⟩ := p.sum_exists ho gx.2.mark.radial prev.mark.radial
    obtain ⟨_,adv⟩ := p.sum_exists ho old.1 (.inl rfl)
    have new := p.single ho (p.transport ho old inc adv) sum
    obtain ⟨_,m⟩ := p.product_exists r pr gx.radial (radial ⟨gy.1,prev⟩)
    obtain ⟨_,t⟩ := p.product_exists r pr (PencilMoves.product_axis m) gx.1
    have eq := p.mul_assoc r pr h.no_box m times t prod
    exact ⟨gx.1,(ih _ _ old m).2.next (new ▸ adv) (eq ▸ t)⟩

end MarkPower

#print axioms RecGraph
#print axioms Equations
#print axioms TotalStep
#print axioms RecGraph.induction
#print axioms RecGraph.cases
#print axioms RecGraph.zero_iff
#print axioms RecGraph.next_iff
#print axioms RecGraph.equations
#print axioms RecGraph.solution_iff
#print axioms RecGraph.value
#print axioms RecGraph.recursion
#print axioms MarkPower
#print axioms MarkPower.zero_iff
#print axioms MarkPower.next_iff
#print axioms MarkPower.value
#print axioms MarkPower.solution_iff
#print axioms MarkPower.radial
#print axioms MarkPower.first
#print axioms MarkPower.add
end Concise.NativeIncidenceDiagram.LocalBook.Axis
