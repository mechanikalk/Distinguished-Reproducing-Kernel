import NativeDirectionRead

/-! Counting takes place in the point carrier. The unit, the zero row,
and the successor relation are read from the untagged observation.
The closure is quantified over predicates on points. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
open Seed
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c d r s t u v l m : X}

open Projective (quadrance spread metric)
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}
open Flow (UnitMark Evaluate Invert)
open Projective (Mark)

def Next (A : X → X → X → Prop) (x y : X) :=
  ∃ u, UnitMark A u ∧ Evaluate A Projective.plus x u y

def Count (A : X → X → X → Prop) (x : X) :=
  ∀ P : X → Prop, (∀ o, Origin (Flow.Contact A) o → P o) →
    (∀ u v, P u → Next A u v → P v) → P x

theorem Reading.next (r : Reading Q e A) (x y : X) :
    Next A x y ↔ Projective.plus Q e x e y :=
  (Flow.identify r.decodes.unit (fun u => Evaluate A Projective.plus x u y)).trans
    (r.arithmetic.plus x e y)

theorem Reading.count (r : Reading Q e A) (x : X) : Count A x ↔ Mark Q e x := by
  constructor
  · intro m P z s
    exact m P (fun o h => z o ((r.decodes.contact.origin o).mpr h))
      (fun u v p n => s u v p ((r.next u v).mp n))
  · intro m P z s
    exact m P (fun o h => z o ((r.decodes.contact.origin o).mp h))
      (fun u v p n => s u v p ((r.next u v).mpr n))

theorem Count.induction (m : Count A x) (P : X → Prop)
    (z : ∀ o, Origin (Flow.Contact A) o → P o)
    (s : ∀ x y, Count A x → P x → Next A x y → P y) : P x :=
  (m (fun x => Count A x ∧ P x) (fun _ ho => ⟨fun _ h _ => h _ ho,z _ ho⟩)
    (fun u v g n => ⟨fun T h t => t u v (g.1 T h t) n,s u v g.1 g.2 n⟩)).2

structure Counting (A : X → X → X → Prop) : Prop where
  start : ∃ o e, (∀ x, Origin (Flow.Contact A) x ↔ x=o) ∧ (∀ x, UnitMark A x ↔ x=e) ∧
    o≠e ∧ Count A o ∧ Next A o e
  step : ∀ x, Count A x → ∃ y, Count A y ∧ Next A x y ∧ ∀ z, Next A x z → z=y
  injective : ∀ x y z, Next A x z → Next A y z → x=y
  fresh : ∀ x y, Count A x → Next A x y → ¬ Origin (Flow.Contact A) y
  previous : ∀ x, Count A x → Origin (Flow.Contact A) x ∨ ∃ y, Count A y ∧ Next A y x
  add : ∀ x y, Count A x → Count A y →
    ∃ z, Count A z ∧ Evaluate A Projective.plus x y z ∧ ∀ w, Evaluate A Projective.plus x y w → w=z
  mul : ∀ x y, Count A x → Count A y →
    ∃ z, Count A z ∧ Evaluate A Projective.times x y z ∧ ∀ w, Evaluate A Projective.times x y w → w=z
  pow : ∀ x y, Count A x → Count A y →
    ∃ z, Count A z ∧ Evaluate A Projective.exponent x y z ∧
      ∀ w, Evaluate A Projective.exponent x y w → w=z

theorem mark_power (p : ReciprocalPanel Q e f i) (mx : Mark Q e x)
    (pow : Projective.exponent Q e x y z) : Mark Q e z :=
  pow.2 (fun _ v => Mark Q e v) (fun _ _ => p.mark_unit)
    (fun _ _ _ _ v _ g => p.mark_mul v mx g)

theorem Observed.counting (h : Observed A) : Counting A := by
  obtain ⟨e,f,d,_,r,g⟩ := h.solution
  obtain ⟨o,ho,ro,ne,zero⟩ := g.laws.zero
  have p := (d.mobile ho).panel
  have u := g.laws.one
  have ar := r.arithmetic
  have one := (g.laws.commutative _ _ _ u ro).1.mp (g.laws.identities o e ho u).1
  have fresh : NoReturn (Flow.Contact A) e := p.no_return g.clean
  refine ⟨⟨o,e,fun x => ⟨zero x,fun eq => eq.symm ▸ ho⟩,r.decodes.unit,ne,
    (r.count o).mpr (.zero ho),(r.next o e).mpr one⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x k
    have mx := (r.count x).mp k
    obtain ⟨y,_,s,v⟩ := g.laws.plus _ _ mx.radial u
    exact ⟨y,(r.count y).mpr (mx.step s),(r.next x y).mpr s,
      fun z n => v z ((r.next x z).mp n)⟩
  · intro x y z a b
    have l := (r.next x z).mp a
    have t := (r.next y z).mp b
    obtain ⟨_,_,_,v⟩ := g.laws.difference _ _ l.2.2.1 u
    exact (v _ ((g.laws.commutative _ _ _ l.1 u).1.mp l)).trans
      (v _ ((g.laws.commutative _ _ _ t.1 u).1.mp t)).symm
  · exact fun x y k n => fresh ((r.count x).mp k) ((r.next x y).mp n)
  · intro x k
    exact (mark_cases ((r.count x).mp k)).imp_right
      (fun ⟨y,m,s⟩ => ⟨y,(r.count y).mpr m,(r.next y x).mpr s⟩)
  · intro x y a b
    have mx := (r.count x).mp a
    have my := (r.count y).mp b
    obtain ⟨z,_,s,v⟩ := g.laws.plus _ _ mx.radial my.radial
    exact ⟨z,(r.count z).mpr (p.mark_add mx my s),(ar.plus _ _ _).mpr s,
      fun w j => v w ((ar.plus _ _ _).mp j)⟩
  · intro x y a b
    have mx := (r.count x).mp a
    have my := (r.count y).mp b
    obtain ⟨z,_,s,v⟩ := g.laws.times _ _ mx.radial my.radial
    exact ⟨z,(r.count z).mpr (p.mark_mul mx my s),(ar.times _ _ _).mpr s,
      fun w j => v w ((ar.times _ _ _).mp j)⟩
  · intro x y a b
    have mx := (r.count x).mp a
    have my := (r.count y).mp b
    obtain ⟨z,_,s,v⟩ := p.exponent_value fresh mx.radial my
    exact ⟨z,(r.count z).mpr (mark_power p mx s),(ar.powers _ _ _).mpr s,
      fun w j => v w ((ar.powers _ _ _).mp j)⟩

#print axioms Reading.count
#print axioms Count.induction
#print axioms mark_power
#print axioms Observed.counting
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Direction
