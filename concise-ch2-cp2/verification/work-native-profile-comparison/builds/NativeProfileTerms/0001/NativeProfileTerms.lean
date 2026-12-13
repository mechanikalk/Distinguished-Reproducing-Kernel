import NativeLookupSolution

/-! Drawings of a finite expression are functional on a solution. Transport
of the drawing itself needs only an incidence bijection. In particular,
neither statement presumes an interpretation in a completed field. -/
set_option genInjectivity false
set_option maxHeartbeats 2200000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
  {e f i x y : X} {t : GaussianTerm}

theorem term_axis (h : Three Q e f i) (hx : GaussianTerm.Draw Q e f i t x) :
    Radial Q e x :=
  PencilMoves.drawn_axis h.ground.2.reflection ⟨t,hx⟩

theorem term_single (h : Three Q e f i) (hx : GaussianTerm.Draw Q e f i t x)
    (hy : GaussianTerm.Draw Q e f i t y) : x=y := by
  obtain ⟨_,p,r,s,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  induction t generalizing x y with
  | zero => exact p.zero_unique hx hy
  | one => exact (show x=e from hx).trans (Eq.symm hy)
  | imag => exact (show x=i from hx).trans (Eq.symm hy)
  | neg _ ih =>
    obtain ⟨_,a,_,u,b⟩ := hx
    obtain ⟨_,c,_,v,d⟩ := hy
    obtain rfl := ih a c
    obtain rfl := p.zero_unique u v
    exact p.cancel ho b d
  | add _ _ ih jh =>
    obtain ⟨_,a,_,b,u⟩ := hx
    obtain ⟨_,c,_,d,v⟩ := hy
    obtain rfl := ih a c
    obtain rfl := jh b d
    exact p.single ho u v
  | mul _ _ ih jh =>
    obtain ⟨_,a,_,b,u⟩ := hx
    obtain ⟨_,c,_,d,v⟩ := hy
    obtain rfl := ih a c
    obtain rfl := jh b d
    exact (p.full_rays r s).single u v
  | inv _ ih =>
    obtain ⟨_,a,u⟩ := hx
    obtain ⟨_,b,v⟩ := hy
    obtain rfl := ih a b
    exact (p.full_rays r s).unique u v (p.factors_nonzero r s u (p.unit_from_reflection r)).1

private theorem witness (g : Relabel Q R) {A : X → Prop} {B : Y → Prop}
    (h : ∀ x, A x ↔ B (g.send x)) : (∃ x, A x) ↔ ∃ y, B y := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(h x).mp hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := g.onto y
    exact ⟨_,(h x).mpr hy⟩

theorem term_map (g : Relabel Q R) (e f i : X) (t : GaussianTerm) (x : X) :
    GaussianTerm.Draw Q e f i t x ↔
      GaussianTerm.Draw R (g.send e) (g.send f) (g.send i) t (g.send x) := by
  induction t generalizing x with
  | zero => exact g.origin x
  | one => exact ⟨congrArg g.send,g.inj⟩
  | imag => exact ⟨congrArg g.send,g.inj⟩
  | neg _ ih => exact witness g (fun a => and_congr (ih a) (g.opposite e f a x))
  | inv _ ih => exact witness g (fun a => and_congr (ih a) (g.inverse e f a x))
  | add _ _ ih jh => exact witness g (fun a => and_congr (ih a) (witness g
      (fun b => and_congr (jh b) (g.plus e f a b x))))
  | mul _ _ ih jh => exact witness g (fun a => and_congr (ih a) (witness g
      (fun b => and_congr (jh b) (g.times e f a b x))))

#print axioms term_axis
#print axioms term_single
#print axioms term_map
end Concise.NativeIncidenceDiagram.LocalBook.Profile
