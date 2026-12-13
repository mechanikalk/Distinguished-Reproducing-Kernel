import NativeProfileRows
import NativeProfileArithmetic
import NativeProfileStar

/-! Compare observations of one scalar operation on triples. The table
is a relation on three scalar profiles, and uses no incidence between
the two carriers. An inclusion of these tables will suffice for an
embedding of the incidence rows. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
variable {X Y Z : Type} {Q : X → X → Prop} {R : Y → Y → Prop} {S : Z → Z → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y} {j k m : Z}
variable {t s : GaussianTerm}

def Link (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) (x : X) (p : Y) :=
  Radial Q e x ∧ Radial R a p ∧ SameTests Q e f i x R a b c p

def Covers (Q : X → X → Prop) (e f i : X) (R : Y → Y → Prop) (a b c : Y) :=
  ∀ x y z, StepProduct Q e f x y z →
    ∃ p q r, StepProduct R a b p q r ∧
      SameTests Q e f i x R a b c p ∧ SameTests Q e f i y R a b c q ∧
      SameTests Q e f i z R a b c r

theorem step_axes (g : StepProduct Q e f x y z) :
    Radial Q e x ∧ Radial Q e y ∧ Radial Q e z := by
  obtain ⟨_,⟨_,_,left,right,_⟩,add⟩ := g
  exact ⟨left.1,right.2.1,add.1⟩

theorem step_value (h : Three Q e f i) (rx : Radial Q e x) (ry : Radial Q e y) :
    ∃ z, StepProduct Q e f x y z := by
  obtain ⟨_,moves,mirror,proj,_⟩ := h.ground
  obtain ⟨_,ho⟩ := mirror.origin
  obtain ⟨_,mul⟩ := moves.product_exists mirror proj rx ry
  obtain ⟨_,sum⟩ := moves.sum_exists ho (PencilMoves.product_axis mul) rx
  exact ⟨_,_,mul,sum⟩

theorem Link.flip (g : Link Q e f i R a b c x p) : Link R a b c Q e f i p x :=
  ⟨g.2.1,g.1,g.2.2.symm⟩

theorem Link.unique (g : Link Q e f i R a b c x p) (k : Three R a b c)
    (d : Link Q e f i R a b c x q) : p=q :=
  (axis_tests k g.2.1 d.2.1).mp (g.2.2.symm.trans d.2.2)

theorem Link.draw (g : Link Q e f i R a b c x p) (h : Three Q e f i) (k : Three R a b c)
    (d : t.Draw Q e f i x) : t.Draw R a b c p :=
  (exact_test k).mp ((g.2.2.2.1 _ _).mp ((exact_test h).mpr d))

theorem Link.star (g : Link Q e f i R a b c x p) (h : Three Q e f i) (k : Three R a b c)
    (cx : Conjugate Q e f x y) (cp : Conjugate R a b p q) :
    Link Q e f i R a b c y q :=
  ⟨cx.2.1,cp.2.1,star_tests h k g.2.2 cx cp⟩

theorem Covers.total (d : Covers Q e f i R a b c) (h : Three Q e f i)
    (x : X) (rx : Radial Q e x) : ∃ p, Link Q e f i R a b c x p := by
  obtain ⟨_,g⟩ := step_value h rx rx
  obtain ⟨p,_,_,s,test,_⟩ := d _ _ _ g
  exact ⟨p,rx,(step_axes s).1,test⟩

theorem Covers.draw (d : Covers Q e f i R a b c) (h : Three Q e f i) (k : Three R a b c)
    (dx : t.Draw Q e f i x) (dp : t.Draw R a b c p) : Link Q e f i R a b c x p := by
  obtain ⟨q,g⟩ := d.total h x (term_axis h dx)
  exact term_single k (g.draw h k dx) dp ▸ g

theorem Covers.scalar (d : Covers Q e f i R a b c) (h : Three Q e f i) (k : Three R a b c) :
    ScalarMap Q e f R a b (Link Q e f i R a b c) := by
  refine ⟨d.draw (t:=.one) h k rfl rfl,d.total h,
    fun g => ⟨g.1,g.2.1⟩,fun g => g.2.2.1,?_⟩
  intro x y z p q r gx gy gz step
  obtain ⟨_,_,_,other,u,v,w⟩ := d x y z step
  obtain ⟨rx,ry,rz⟩ := step_axes other
  obtain rfl := gx.unique k ⟨gx.1,rx,u⟩
  obtain rfl := gy.unique k ⟨gy.1,ry,v⟩
  obtain rfl := gz.unique k ⟨gz.1,rz,w⟩
  exact other

theorem covers_iff_scalar (h : Three Q e f i) (k : Three R a b c) :
    Covers Q e f i R a b c ↔ ScalarMap Q e f R a b (Link Q e f i R a b c) := by
  refine ⟨fun d => d.scalar h k,?_⟩
  intro d x y z st
  obtain ⟨rx,ry,rz⟩ := step_axes st
  obtain ⟨p,u⟩ := d.total _ rx
  obtain ⟨q,v⟩ := d.total _ ry
  obtain ⟨r,w⟩ := d.total _ rz
  exact ⟨p,q,r,d.step u v w st,u.2.2,v.2.2,w.2.2⟩

#print axioms Link.draw
#print axioms Link.star
#print axioms Covers.total
#print axioms Covers.scalar
#print axioms covers_iff_scalar
end Concise.NativeIncidenceDiagram.LocalBook.Profile
