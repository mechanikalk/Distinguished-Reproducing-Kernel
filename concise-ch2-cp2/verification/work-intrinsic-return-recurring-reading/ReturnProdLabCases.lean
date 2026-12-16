import ReturnProdLabCross

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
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
variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}


/-- A contact after two independent choices gives one of two laws.
Equal senses imply commutation with D squared. Different senses
imply that the transported motion reverses H. -/
theorem pl_cases (g : uc_base Q e o G) (d : sc_pair Q D D) (h : sc_pair Q H H)
    (test : let T := ir_push D H
      let J := fun x y => ∃ z, H z x ∧ (T z y ∨ T y z)
      ∃ x y z t, J x y ∧ J y z ∧ Q x t ∧ Q z t) :
    rs_natural Q (Chain D D) H ∨
      ∀ {a b c u v}, H a u → ir_push D H a b → ir_push D H u c → H c v → SameRow Q b v := by
  let T := ir_push D H
  let U := Chain (Reverse H) T
  let V := Chain (Reverse H) (Reverse T)
  have B : Bridge Q Q D := ⟨d.1.1,d.1.2.1,fun u v => d.2.2 u v⟩
  have q : sc_pair Q T T := ir_pair B h
  have s : sc_pair Q U U := sc_join (rb_shift_back h) q
  have r : sc_pair Q V V := sc_join (rb_shift_back h) (rb_shift_back q)
  have alt (flip : ∀ {x y z}, V x y → U y z → SameRow Q x z) :
      ∀ {a b c u v}, H a u → T a b → T u c → H c v → SameRow Q b v := by
    intro a b c u v au ab uc cv k
    exact (flip (x:=v) (y:=u) (z:=b) ⟨c,cv,uc⟩ ⟨a,au,ab⟩ k).symm
  obtain ⟨x,y,z,t,⟨a,ax,l⟩,⟨b,by',m⟩,xt,zt⟩ := test
  rcases l with ay|ya <;> rcases m with bz|zb
  · obtain ⟨c,w,ca,wy,cw⟩ := ay
    obtain ⟨i,j,ib,jz,ij⟩ := bz
    exact .inl (sq_cross g d h ⟨x,y,z,t,
      ⟨c,⟨a,ca,ax⟩,w,cw,wy⟩,⟨i,⟨b,ib,by'⟩,j,ij,jz⟩,xt,zt⟩)
  · exact .inr (alt (pl_cycle g s r (y:=y) ⟨a,ax,ay⟩ ⟨b,by',zb⟩ xt zt).2)
  · exact .inr (alt (pl_cycle g r s (y:=y) ⟨a,ax,ya⟩ ⟨b,by',bz⟩ xt zt).1)
  · exact .inl (pl_back g d h r (fun ab bc sa sv => ⟨_,bc,_,_,sv,ab,sa⟩)
      (sq_recurrence g r ⟨x,y,z,t,⟨a,ax,ya⟩,⟨b,by',zb⟩,xt,zt⟩))

/-- Every transported double step factors through a double step
of the transported action, even when names repeat. -/
theorem pl_doubled (d : sc_pair Q D D)
    (ord : rs_natural Q (Chain (ir_push D H) (ir_push D H)) H) :
    rs_natural Q (ir_push D (Chain H H)) H := by
  have twice : ∀ {a c}, ir_push D (Chain H H) a c →
      Chain (ir_push D H) (ir_push D H) a c := by
    rintro a c ⟨x,y,xa,yc,z,xz,zy⟩
    obtain ⟨w,zw⟩ := d.1.1 z
    exact ⟨w,⟨x,z,xa,zw,xz⟩,⟨z,y,zw,yc,zy⟩⟩
  intro a b u v t au ab bt uv
  exact ord (twice au) ab (twice bt) uv

/-- When a relation both commutes with and inverts H, H is an
involution on rows. -/
theorem pl_tie (h : sc_pair Q H H) (q : sc_pair Q T T)
    (ord : rs_natural Q T H)
    (rev : ∀ {a b c u v}, H a u → T a b → T u c → H c v → SameRow Q b v) :
    ∀ x y z, H x y → H y z → SameRow Q x z := by
  intro x y z xy yz
  obtain ⟨a,xa⟩ := q.1.1 x
  obtain ⟨b,yb⟩ := q.1.1 y
  obtain ⟨c,zc⟩ := q.1.1 z
  obtain ⟨u,bu⟩ := h.1.1 b
  exact (ge_rows q xa zc).mpr (fun k => (rev xy xa yb bu k).trans (ord yb yz zc bu k).symm)

#print axioms pl_cases
#print axioms pl_doubled
#print axioms pl_tie
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

