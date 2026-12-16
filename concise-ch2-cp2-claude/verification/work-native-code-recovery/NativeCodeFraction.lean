import NativeProfileSolution

/-! Fractions whose two integer expressions are interpreted by drawings.
The positive denominator is part of the exhibited drawing. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open PencilMoves (zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
variable {X Y : Type} {Q : X → X → Prop} {R : Y → Y → Prop}
variable {e f i x y z w o u v : X} {a b c p q l : Y}

structure Part where
  top : IntegerTerm
  bot : IntegerTerm

namespace Part
def At (s : Part) (Q : X → X → Prop) (e f x : X) :=
  ∃ d r, s.bot.Draw Q e f d ∧ s.top.Draw Q e f r ∧
    PositiveMark Q e f d ∧ LiteralPoint Q e f r ∧ Times Q e f d x r

def nil : Part := ⟨.nat 0,.one⟩
def unit : Part := ⟨.one,.one⟩
def opposite (s : Part) : Part := ⟨.neg s.top,s.bot⟩
def sum (s t : Part) : Part :=
  ⟨.add (.mul t.bot s.top) (.mul s.bot t.top),.mul s.bot t.bot⟩
def product (s t : Part) : Part := ⟨.mul s.top t.top,.mul s.bot t.bot⟩

variable {s t : Part}

theorem At.real (g : s.At Q e f x) : FiniteReal Q e f x := by
  obtain ⟨_,_,_,_,a,b,c⟩ := g
  exact ⟨_,_,a,b,c⟩

variable (h : Three Q e f i)
include h

theorem zero (ho : Origin Q o) : nil.At Q e f o :=
  ⟨e,o,rfl,ho,h.positive_unit,⟨0,ho⟩,h.ground.2.moves.one_times (zero_axis ho)⟩

theorem one : unit.At Q e f e :=
  ⟨e,e,rfl,rfl,h.positive_unit,h.positive_unit.literal,h.ground.2.moves.one_times (.inl rfl)⟩

theorem At.add (g : s.At Q e f x) (l : t.At Q e f y) (add : Plus Q e f x y z) :
    (s.sum t).At Q e f z := by
  obtain ⟨_,m,r,d,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨A,U,da,du,a,u,ax⟩ := g
  obtain ⟨B,V,db,dv,b,v,by'⟩ := l
  obtain ⟨C,ab⟩ := m.product_exists r d a.axis b.axis
  obtain ⟨T,bu⟩ := m.product_exists r d b.axis (product_axis ax)
  obtain ⟨W,av⟩ := m.product_exists r d a.axis (product_axis by')
  obtain ⟨O,plus⟩ := m.sum_exists ho (product_axis bu) (product_axis av)
  exact ⟨C,O,⟨A,da,B,db,ab⟩,⟨T,⟨B,db,U,du,bu⟩,W,⟨A,da,V,dv,av⟩,plus⟩,
    h.mark_product a b ab,
    h.signed_sum (h.signed_product b.literal u bu) (h.signed_product a.literal v av) plus,
    h.clear_sum ax by' add ab bu av plus⟩

theorem At.mul (g : s.At Q e f x) (l : t.At Q e f y) (mul : Times Q e f x y z) :
    (s.product t).At Q e f z := by
  obtain ⟨_,m,r,d,_⟩ := h.ground
  obtain ⟨A,U,da,du,a,u,ax⟩ := g
  obtain ⟨B,V,db,dv,b,v,by'⟩ := l
  obtain ⟨C,ab⟩ := m.product_exists r d a.axis b.axis
  obtain ⟨W,uv⟩ := m.product_exists r d (product_axis ax) (product_axis by')
  exact ⟨C,W,⟨A,da,B,db,ab⟩,⟨U,du,V,dv,uv⟩,h.mark_product a b ab,
    h.signed_product u v uv,h.clear_product ax by' mul ab uv⟩

theorem At.neg (g : s.At Q e f x) (op : Opposite Q e f x y) :
    s.opposite.At Q e f y := by
  obtain ⟨_,m,r,d,_⟩ := h.ground
  obtain ⟨A,U,da,du,a,u,ax⟩ := g
  obtain ⟨o,ho,add⟩ := op
  obtain ⟨V,ay⟩ := m.product_exists r d a.axis ((m.vertical ho).mpr add).axes.2.1
  have az : Times Q e f A o o := ⟨A,e,m.on_axis a.axis ho,m.on_axis (.inl rfl) ho,a.axis⟩
  have opp : Opposite Q e f U V := ⟨o,ho,m.left_dist r d h.no_box add ax ay az⟩
  exact ⟨A,V,da,⟨U,du,opp⟩,a,h.signed_opp u opp,ay⟩

omit h in
theorem share (k : Three R a b c) (g : FiniteReal Q e f x) :
    ∃ s : Part, s.At Q e f x ∧ ∃ p, s.At R a b p := by
  obtain ⟨d,u,⟨n,hd⟩,⟨j,hu⟩,ax⟩ := g
  obtain ⟨_,m,_,pr,_⟩ := k.ground
  obtain ⟨D,hD,_⟩ := int_exists k (.nat n.succ)
  obtain ⟨U,hU,ru⟩ := int_exists k (.lit j)
  have pd : PositiveMark R a b D := ⟨n,hD⟩
  obtain ⟨p,_,dp,_⟩ := m.divide pr pd.axis (k.mark_nonzero pd) ru
  exact ⟨⟨.lit j,.nat n.succ⟩,⟨d,u,hd,hu,⟨n,hd⟩,⟨j,hu⟩,ax⟩,
    p,D,U,hD,hU,pd,⟨j,hU⟩,dp⟩

#print axioms At.add
#print axioms At.mul
#print axioms At.neg
#print axioms share
end Part
end Concise.NativeIncidenceDiagram.LocalBook.Profile
