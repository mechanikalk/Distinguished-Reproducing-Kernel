import ReturnUniformFlipBase

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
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
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

variable {M N : X → X → Prop}


variable {U V : X → X → Prop}

open NativeIncidencePlane (Numeral)
variable {n m' : Nat}

variable {J : X → X → Prop}

/-- The loop at the former unit identifies the involution with
    negation on its whole axis. -/
theorem uf_flip_minus (p : Spine Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (rx : Radial Q e x) (xy : J x y) :
    Plus Q e f x y o := by
  obtain ⟨k,ek,q⟩ := loop
  have op := Seed.moves p.incidence p.moves
  have re : Radial Q e e := .inl rfl
  obtain ⟨t,et⟩ := op.solve p.origin re (zero_axis p.origin)
  have st := (p.incidence.projective_plus p.moves _ _ _).mpr et
  have to' := (ex_successor h st.2.1).mpr st
  have te := (h.2.1.2.2.2 t o to').resolve_right fun ⟨u,_,ou⟩ => p.origin u ou
  have tk := sep (p.separate (rb_shift_meet h.1 te (h.1 _ _ q))
    (link (flip ((p.low t).mp st.2.1)) ((p.low k).mp ((s.2.2.2 ek e).mp re))))
  subst t
  exact p.right_dist et (p.unit_left rx) (sc_product p j ek rx xy) (p.times_zero_left rx)

/-- In U coordinates the flipped displacement satisfies 2x+y=1. -/
theorem uf_flip_next (p : Spine Q e f o) (h : ex_joint Q e o M)
    (s : ge_direct_map Q J) (j : sc_pair Q J J) (sep : ∀ {x y}, SameRow Q x y → x=y)
    (loop : ge_direct_twist Q J e e) (d : sc_pair Q U V) (ea : U e a)
    (ba : V b a) (ee : Plus Q e f e e b) (rx : Radial Q e x) (xz : U x z)
    (next : Chain J (Chain (Reverse V) (Chain M U)) z w) :
    ∃ y t, U y w ∧ Radial Q e y ∧ Plus Q e f x x t ∧ Plus Q e f t y e := by
  obtain ⟨v,zv,l,lv,y,ly,yw⟩ := next
  have r := sc_swap h.1 d
  obtain ⟨t,tz⟩ := r.1.2.1 z
  have xx := uf_double_preimage p (fun _ _ => sep) d ea ba ee rx xz tz
  have rz := p.parallel_axis (sc_parallel p d) (sc_fixed p d) rx xz
  have vv := uf_flip_minus p h s j sep loop rz zv
  have rb : sc_pair Q (Reverse V) (Reverse U) := rb_shift_back r
  have rl := p.parallel_axis (sc_parallel p rb) (sc_fixed p rb) ((s.2.2.2 zv e).mp rz) lv
  have sum := gr_dilate_add h rb (show Reverse V z t from tz) lv (sc_fixed p rb)
    ((p.incidence.projective_plus p.moves _ _ _).mpr vv).2.2.2
  have tl := (p.incidence.projective_plus p.moves _ _ _).mp
    ⟨xx.1,rl,zero_axis p.origin,sum⟩
  have ey := (p.incidence.projective_plus p.moves _ _ _).mp ((ex_successor h rl).mp ly)
  have op := Seed.moves p.incidence p.moves
  have oe := op.commute p.origin (op.plus_zero (a:=e) (.inl rfl) p.origin)
  exact ⟨y,t,yw,ey.1,xx,add_chain p tl (op.commute p.origin ey) oe⟩

#print axioms uf_flip_minus
#print axioms uf_flip_next
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
