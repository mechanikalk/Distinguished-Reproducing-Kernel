import NativeCompleteBook

/-! A degree step by divided differences. Agreement on any generated tail separates values. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l d m n : X}

open Projective (quadrance spread metric)
variable {h : X} {F G H : X → X → Prop} {L : (X → X → Prop) → Prop}

def PolyTotal (Q : X → X → Prop) (e : X) (F : X → X → Prop) :=
  ∀ t, Radial Q e t → ∃ z, Radial Q e z ∧ F t z

def PolyNext (Q : X → X → Prop) (e f : X) (L : (X → X → Prop) → Prop) (F : X → X → Prop) :=
  PolyTotal Q e F ∧ ∀ m, Radial Q e m →
    ∃ b G, Radial Q e b ∧ F m b ∧ L G ∧
      ∀ t h v u w, Plus Q e f m h t → F t v → G t u → Times Q e f h u w → Plus Q e f b w v

def PolyAgrees (Q : X → X → Prop) (e : X) (F G : X → X → Prop) (t : X) :=
  ∀ v w, Radial Q e v → Radial Q e w → F t v → G t w → v=w

def PolySeparates (Q : X → X → Prop) (e f : X) (L : (X → X → Prop) → Prop) :=
  ∀ F G, L F → L G → ∀ m, Mark Q e m →
    (∀ t k, Mark Q e k → Plus Q e f m k t → PolyAgrees Q e F G t) →
    ∀ t, Radial Q e t → PolyAgrees Q e F G t

def PolyGrow (Q : X → X → Prop) (e f x a : X) (F : X → X → Prop) (t z : X) :=
  ∃ v u w, F t v ∧ Plus Q e f t x u ∧ Times Q e f v u w ∧ Plus Q e f a w z

structure PolyLevel (Q : X → X → Prop) (e f : X) (L : (X → X → Prop) → Prop) : Prop where
  total : ∀ F, L F → PolyTotal Q e F
  separate : PolySeparates Q e f L
  grow : ∀ F, L F → ∀ x a, Radial Q e x → Radial Q e a → PolyNext Q e f L (PolyGrow Q e f x a F)

theorem poly_next_separates (p : Spine Q e f o) (a : Anchor Q e) (l : PolyLevel Q e f L) :
    PolySeparates Q e f (PolyNext Q e f L) := by
  intro F G hf hg m mm agree
  have ops := Seed.moves p.incidence p.moves
  have add := p.incidence.projective_plus p.moves
  obtain ⟨b,U,rb,fb,lu,du⟩ := hf.2 m mm.radial
  obtain ⟨d,V,rd,gd,lv,dv⟩ := hg.2 m mm.radial
  obtain rfl := agree m o (Mark.zero p.origin) (ops.plus_zero mm.radial p.origin) b d rb rd fb gd
  have re : Radial Q e e := .inl rfl
  obtain ⟨s,ms⟩ := ops.sum_exists p.origin mm.radial re
  have sm : Mark Q e s := mm.step ((add _ _ _).mpr ms)
  have sep : ∀ t, Radial Q e t → PolyAgrees Q e U V t := by
    refine l.separate _ _ lu lv s sm ?_
    intro t k mk sk u v ru rv hu hv
    obtain ⟨h,ek⟩ := ops.sum_exists p.origin re mk.radial
    have nh := no_return p a mk ((add _ _ _).mpr (ops.commute p.origin ek))
    have mh := p.plus_medial (ops.plus_zero mm.radial p.origin) ek ms
      (ops.commute p.origin (ops.plus_zero mk.radial p.origin)) sk
    obtain ⟨_,ru',ft⟩ := hf.1 t sk.1
    obtain ⟨_,rv',gt⟩ := hg.1 t sk.1
    obtain rfl := agree t h (mark_add p (depth_unit p) mk ek) mh _ _ ru' rv' ft gt
    obtain ⟨_,hu'⟩ := p.product ek.1 ru
    obtain ⟨_,hv'⟩ := p.product ek.1 rv
    have eq := ops.cancel p.origin (du _ _ _ _ _ mh ft hu hu') (dv _ _ _ _ _ mh gt hv hv')
    exact cancel_factor p.incidence.rays nh hu' (eq.symm ▸ hv')
  intro t rt u v _ _ fu gv
  obtain ⟨h,mh⟩ := ops.solve p.origin mm.radial rt
  obtain ⟨_,ra,ua⟩ := l.total U lu t rt
  obtain ⟨_,rc,vc⟩ := l.total V lv t rt
  obtain rfl := sep t rt _ _ ra rc ua vc
  obtain ⟨_,prod⟩ := p.product (((add _ _ _).mpr mh).2.1) ra
  exact p.incidence.single p.moves (du _ _ _ _ _ mh fu ua prod) (dv _ _ _ _ _ mh gv vc prod)

#print axioms PolyTotal
#print axioms PolyNext
#print axioms PolyAgrees
#print axioms PolySeparates
#print axioms PolyGrow
#print axioms PolyLevel
#print axioms poly_next_separates
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
