import NativePolarRoots

/-! Reflection exchanges the two admissible last marks. The codes
stay unchanged as syntax while all their point witnesses are moved
by the same incidence bijection. -/
set_option genInjectivity false
set_option maxHeartbeats 3800000
namespace Concise.NativeIncidenceDiagram
open NativeIncidencePlane (Origin Radial Plus Times Opposite Conjugate)
variable {X : Type} {Q : X → X → Prop} {e f i j x y : X} {c : GaussianCode}
  {a : Nat → X}

namespace Relabel
variable (g : Relabel Q Q)
include g

private theorem image_ex {A B : X → Prop} (h : ∀ x, A x ↔ B (g.send x)) :
    (∃ x, A x) ↔ ∃ y, B y := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,(h x).mp hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := g.onto y
    exact ⟨x,(h x).mpr hy⟩

private theorem term_image (t : GaussianTerm) (x : X) : GaussianTerm.Draw Q e f i t x ↔
    GaussianTerm.Draw Q (g.send e) (g.send f) (g.send i) t (g.send x) := by
  induction t generalizing x with
  | zero => exact g.origin x
  | one => exact ⟨congrArg g.send,g.inj⟩
  | imag => exact ⟨congrArg g.send,g.inj⟩
  | neg _ ih => exact g.image_ex (fun a => and_congr (ih a) (g.opposite e f a x))
  | inv _ ih => exact g.image_ex (fun a => and_congr (ih a) (g.inverse e f a x))
  | add _ _ ih jh => exact g.image_ex (fun a => and_congr (ih a) (g.image_ex
      (fun b => and_congr (jh b) (g.plus e f a b x))))
  | mul _ _ ih jh => exact g.image_ex (fun a => and_congr (ih a) (g.image_ex
      (fun b => and_congr (jh b) (g.times e f a b x))))

variable (he : g.send e=e) (hf : g.send f=f) (hi : g.send i=j)
include he hf hi

private theorem encoded_image (x : X) :
    PointEncoded Q e f i c x ↔ PointEncoded Q e f j c (g.send x) := by
  apply exists_congr
  intro t
  have k := g.term_image (e:=e) (f:=f) (i:=i) t x
  rw [he,hf,hi] at k
  exact and_congr Iff.rfl k

private theorem near_image (x y : X) : (x=y ∨ PointWithin Q e f i x y c) ↔
    (g.send x=g.send y ∨ PointWithin Q e f j (g.send x) (g.send y) c) := by
  have norm (a b : X) : NormGraph Q e f a b ↔ NormGraph Q e f (g.send a) (g.send b) := by
    apply g.image_ex
    intro v
    have t := and_congr (g.conjugate e f a v) (g.times e f v a b)
    rw [he,hf] at t
    exact t
  apply or_congr ⟨congrArg g.send,g.inj⟩
  iterate 5
    apply g.image_ex
    intro
  rename_i d a w b r
  have t := and_congr (g.difference e f x y d) (and_congr (norm d a)
    (and_congr (norm w b) (and_congr (g.plus e f a b r) (g.encoded_image (c:=c) he hf hi r))))
  rw [he,hf] at t
  exact t

private theorem rapid_image (ha : PointRapid Q e f i a) :
    PointRapid Q e f j (fun n => g.send (a n)) := by
  obtain ⟨c,k,u⟩ := ha
  exact ⟨c,fun n => (g.encoded_image he hf hi _).mp (k n),u⟩

private theorem tends_image (x : X) :
    PointTends Q e f i a x ↔ PointTends Q e f j (fun n => g.send (a n)) (g.send x) := by
  constructor
  · intro t c hc
    obtain ⟨m,hm⟩ := t c hc
    exact ⟨m,fun n h => (g.near_image he hf hi _ _).mp (hm n h)⟩
  · intro t c hc
    obtain ⟨m,hm⟩ := t c hc
    exact ⟨m,fun n h => (g.near_image he hf hi _ _).mpr (hm n h)⟩

private theorem to_image (ha : PointRapidTo Q e f i a x) :
    PointRapidTo Q e f j (fun n => g.send (a n)) (g.send x) :=
  ⟨g.rapid_image he hf hi ha.1,(g.tends_image he hf hi x).mp ha.2⟩

private theorem pull_graph {T : X → X → X → Prop}
    (test : PointGraph Q e f j T)
    (eq : ∀ a b c, T a b c ↔ T (g.send a) (g.send b) (g.send c)) : PointGraph Q e f i T :=
  fun a b c k => (eq _ _ _).mpr (test (g.to_image he hf hi a) (g.to_image he hf hi b)
    (g.to_image he hf hi c) (fun n => (eq _ _ _).mp (k n)))

theorem exchange_tests (hj : g.send j=i) (h : PointTests Q e f i) (s : SparseTests Q e f i) :
    PointTests Q e f j ∧ SparseTests Q e f j := by
  have plus : PointGraph Q e f j (Plus Q e f) := g.pull_graph he hf hj h.plus (fun a b c => by
    have t := g.plus e f a b c
    rw [he,hf] at t
    exact t)
  have times : PointGraph Q e f j (Times Q e f) := g.pull_graph he hf hj h.times (fun a b c => by
    have t := g.times e f a b c
    rw [he,hf] at t
    exact t)
  have hit (x y : X) (hx : Radial Q e x) (hy : Radial Q e y) (t : Q x y) :
      PointReached Q e f j x ∨ PointReached Q e f j y := by
    obtain ⟨a,rfl⟩ := g.onto x
    obtain ⟨b,rfl⟩ := g.onto y
    have ar := (g.radial e a).mpr (by rw [he]; exact hx)
    have br := (g.radial e b).mpr (by rw [he]; exact hy)
    have send {x} : PointReached Q e f i x → PointReached Q e f j (g.send x) :=
      fun ⟨_,ha⟩ => ⟨_,g.to_image he hf hi ha⟩
    exact (h.hit a b ar br ((g.respects _ _).mpr t)).imp send send
  refine ⟨⟨?_,plus,times,?_,hit⟩,?_,plus,times,hit⟩
  · intro u hu
    obtain ⟨x,hx⟩ := h.finish (g.rapid_image he hf hj hu)
    obtain ⟨v,rfl⟩ := g.onto x
    exact ⟨v,(g.tends_image he hf hj v).mpr hx⟩
  · intro u v x y a b k
    have eq (a b : X) : Conjugate Q e f a b ↔ Conjugate Q e f (g.send a) (g.send b) := by
      have t := g.conjugate e f a b
      rw [he,hf] at t
      exact t
    exact (eq x y).mpr (h.conjugate (g.to_image he hf hj a) (g.to_image he hf hj b)
      (fun n => (eq _ _).mp (k n)))
  · intro u hu
    obtain ⟨φ,x,hφ,hx⟩ := s.thin (g.rapid_image he hf hj hu)
    obtain ⟨v,rfl⟩ := g.onto x
    refine ⟨φ,v,hφ,fun c hc => ?_⟩
    obtain ⟨m,hm⟩ := hx c hc
    exact ⟨m,fun n hn => ⟨(g.near_image he hf hj _ _).mpr (hm n hn).1,
      (g.near_image he hf hj _ _).mpr (hm n hn).2⟩⟩

end Relabel

namespace LocalBook.Three
variable (h : Three Q e f i)
include h

private theorem rebuild (r : Reflection Q e f j) (t : PointTests Q e f j)
    (s : SparseTests Q e f j) : Three Q e f j := by
  obtain ⟨sep,p,_,pr,_⟩ := h.ground
  have point : PointGround Q e f j :=
    ⟨h.no_box,p.grid,p.drawings r (p.full_rays r pr),h.point.units,t⟩
  refine ⟨fun _ => ⟨[1,2,3,4,5],?_,?_,rfl⟩,fun _ => ⟨[16],?_,?_,rfl⟩,
    fun _ => ⟨[0,1,2,3,4,5,6,7],?_,?_,rfl⟩⟩
  all_goals first
    | exact fun h => Bool.noConfusion (LocalCheck.present_iff.mpr h)
    | intro n hn
      repeat' (cases hn <;> first | exact sep | exact p.grid | exact p.diagonal | exact p.rise | exact p.shear | exact r | exact pr | exact s | exact point | rename_i hn)

theorem orientations : ∃ j m, i≠j ∧ Opposite Q e f i j ∧ Conjugate Q e f i j ∧
    Opposite Q e f e m ∧ (∀ x, Times Q e f x x m ↔ x=i ∨ x=j) ∧
    (∀ x, Three Q e f x ↔ x=i ∨ x=j) := by
  obtain ⟨_,p,r,pr,s⟩ := h.ground
  have copy := r
  obtain ⟨g,ge,gf,opp,test⟩ := copy
  have ci := (Reflection.graph p.grid r.origin p.make g ge test i _).mpr
    ⟨PencilMoves.drawn_axis r ⟨.imag,(rfl : i=i)⟩,rfl⟩
  have rev := p.conj_involutive r pr h.no_box ci
  have gi := ((Reflection.graph p.grid r.origin p.make g ge test _ _).mp rev).2.symm
  obtain ⟨t,s'⟩ := g.exchange_tests ge gf rfl gi h.point.limits s
  have neg := (g.opposite e f i (g.send i)).mp opp
  rw [ge,gf] at neg
  have other := h.rebuild ⟨g,ge,gf,neg,test⟩ t s'
  obtain ⟨m,hm,ii⟩ := h.square
  refine ⟨_,m,h.opposite_distinct opp,opp,ci,hm,h.roots opp ii,fun x =>
    ⟨fun k => (h.roots opp ii x).mp (h.same_square k hm),?_⟩⟩
  exact fun eq => eq.elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ other)

#print axioms Relabel.exchange_tests
#print axioms orientations
end LocalBook.Three
end Concise.NativeIncidenceDiagram
