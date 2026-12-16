import PositivePoint

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power)

/-- If d = 1+w and b = ad+h, then wb+h = (wa+h)d.
    The nonzero norm wa+h has an inverse which is itself a norm. -/
theorem positive_dilute_weights (p : Spine Q e f o) (anc : Anchor Q e) (ab : Abelian Q e f)
    (inc : Plus Q e f e w d) (sw : SquareValue Q e f w) (nw : ¬ Origin Q w)
    (sa : SquareValue Q e f a) (na : ¬ Origin Q a)
    (prod : Times Q e f a d t) (sh : SquareValue Q e f h) (ex : Plus Q e f t h b) :
    ∃ i x n y l, SquareValue Q e f i ∧ Times Q e f w a x ∧ Plus Q e f x h n ∧
      Times Q e f i n e ∧ Times Q e f w b y ∧ Plus Q e f y h l ∧ Times Q e f i l d := by
  have op := Seed.moves p.incidence p.moves
  have rw0 := (norm_square_fixed p sw).1
  have rh := (norm_square_fixed p sh).1
  obtain ⟨ra,rd⟩ := product_axes prod
  obtain ⟨x,wa⟩ := p.product rw0 ra
  have sx := square_product p (unit_central ab) sw sa wa
  have nx := p.product_nonzero nw na wa
  obtain ⟨n,xh⟩ := op.sum_exists p.origin (product_axis wa) rh
  have sn := square_sum p anc sx sh xh
  have nn := norm_sum_live p sx sh nx xh
  obtain ⟨i,_,_,ni,inn,_⟩ := p.two_sided_inverse xh.1 nn
  have si := square_inverse p (unit_central ab) sn ni
  obtain ⟨k,wt⟩ := p.product rw0 (product_axis prod)
  obtain ⟨y,wb⟩ := p.product rw0 ex.1
  obtain ⟨v,wh⟩ := p.product rw0 rh
  obtain ⟨s,dh⟩ := p.product rd rh
  obtain ⟨l,nd⟩ := p.product xh.1 rd
  have xd := p.associate wa prod wt
  have kv := p.left_dist ex wt wh wb
  have vh := op.commute p.origin (p.right_dist inc (p.unit_left rh) wh dh)
  have ks := p.right_dist xh xd (ab dh) nd
  obtain ⟨q,yh⟩ := op.sum_exists p.origin (product_axis wb) rh
  have eq := p.plus_assoc kv vh yh ks
  exact ⟨i,x,n,y,l,si,wa,xh,inn,wb,eq ▸ yh,p.inverse_undo inn nd⟩

/-- Interpolate the four cells by adjoining the origin point to the mixture.
    The same weights and normalization apply at all four cells. -/
theorem positive_dilute (r : ReturnsAt K e f o)
    (em : Plus (Links K) e f e m o) (ee : K e e d) {L : X → X → X → Prop}
    (mix : positive_mix K e f L) (oo : L o o a) (oe : L o e a) (om : L o m a)
    (diag : L e e b) (sa : SquareValue (Links K) e f a) (na : ¬ Origin (Links K) a)
    (prod : Times (Links K) e f a d t)
    (ex : ∃ h, SquareValue (Links K) e f h ∧ Plus (Links K) e f t h b) :
    positive_four K e f o := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨h,sh,ex⟩ := ex
  obtain ⟨_,⟨w,sw,inc⟩,_⟩ := Temperature.diagonal r ee
  have nw := (norm_strict p inc).mp (fun eq => p.unit ((ball_compact_unit r ee).mp eq.symm))
  obtain ⟨i,x,n,y,l,si,wa,xh,inn,wb,yh,il⟩ :=
    positive_dilute_weights p anc ab inc sw nw sa na prod sh ex
  let Q := Links K
  let point := fun u v z => ∃ s t, K u o s ∧ K o v t ∧ Times Q e f s t z
  let scale := fun (c : X) (A : X → X → X → Prop) u v z => ∃ a, A u v a ∧ Times Q e f c a z
  let add := fun (A B : X → X → X → Prop) u v z => ∃ a b, A u v a ∧ B u v b ∧ Plus Q e f a b z
  let M := scale i (add (scale w L) (scale h point))
  have mixM : positive_mix K e f M := by
    intro P atom sum weight
    exact weight i _ si (sum _ _ (weight w L sw (mix P atom sum weight))
      (weight h point sh (atom o)))
  have term (u v : X) : scale h point u v h :=
    ⟨e,⟨e,e,positive_column r u,r.1.1 v,p.unit_left (.inl rfl)⟩,p.unit_right (norm_square_fixed p sh).1⟩
  have same {u v} (val : L u v a) : M u v e :=
    ⟨n,⟨x,h,⟨a,val,wa⟩,term u v,xh⟩,inn⟩
  exact ⟨m,M,d,em,mixM,same oo,same oe,same om,
    ⟨l,⟨y,h,⟨b,diag,wb⟩,term e e,yh⟩,il⟩,ee⟩

#print axioms positive_dilute_weights
#print axioms positive_dilute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Positive
