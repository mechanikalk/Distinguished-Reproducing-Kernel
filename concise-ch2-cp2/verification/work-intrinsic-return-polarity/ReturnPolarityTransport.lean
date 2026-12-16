import ReturnPolarityLocal
import ReturnPolaritySum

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


theorem po_fix (g : gr_base Q e o M) (b : Bridge Q Q D) : D o o := by
  obtain ⟨x,ox⟩ := b.left o
  exact ((uf_classify g x).1.mp ((b.origin ox).mp (gr_origin g).1)) ▸ ox

theorem po_bridge (g : gr_base Q e o M) (b : Bridge Q Q D) :
    Bridge (po_flip Q o) (po_flip Q o) D :=
  po_carry b (po_fix g b)

theorem po_rotate (g : gr_base Q e o M) (d : rb_turn Q D) :
    rb_turn (po_flip Q o) D := by
  have b := po_bridge g (show Bridge Q Q D from ⟨d.1,d.2.1,d.2.2.1⟩)
  exact ⟨b.left,b.right,b.edge,fun U V m =>
    d.2.2.2 _ _ ((po_pairs g (po_opposite g)).mp m)⟩

/-- The changed step is the old displacement after reversal of the
    input. In particular the image of zero is unchanged. -/
theorem po_step (g : gr_base Q e o M) :
    ex_shift (po_flip Q o) e o (Chain (po_neg Q o) M) := by
  have p := po_opposite g
  obtain ⟨j,oo⟩ := po_neg_parallel g
  have t := chain_parallel j g.2.1.1
  refine ⟨⟨t.total,t.onto,?_⟩,⟨_,oo,g.2.1.2.1⟩,?_⟩
  · intro k _ _ _ _ nk xu yv
    exact (po_same g p).trans ((t.compare (fun z => nk ((po_org g p).mpr z)) xu yv).trans
      (po_same g p).symm)
  rintro x y ⟨u,xu,uy⟩
  rcases g.2.1.2.2 u y uy with ue|⟨v,rv,yv⟩
  · obtain ⟨a,ea⟩ := p.1.1.1 e
    exact .inl ⟨a,ea,(p.1.2.2 (p.2 xu) ea).mp ue⟩
  obtain ⟨a,va,ra⟩ := po_radial g p rv
  exact .inr ⟨a,(po_ray g p).mpr ra,v,p.2 va,yv⟩

/-- All base tests survive on the same points and marks. Only the
    input to the trial displacement is reversed. -/
theorem po_base (g : gr_base Q e o M) :
    gr_base (po_flip Q o) e o (Chain (po_neg Q o) M) := by
  have p := po_opposite g
  have sym := po_sym g p
  have step := po_step g
  have live := ex_live_e g.1 g.2.1
  have ne : e≠o := fun eq => live (eq.symm ▸ (gr_origin g).1)
  have loc := po_local g p
  obtain ⟨t,_,et⟩ := uf_positive g
  obtain ⟨w,tw⟩ := p.1.1.1 t
  have hit : po_flip Q o e w := ⟨t,p.2 tw,et⟩
  have ax := ge_preaxis hit loc (ge_prior sym ((po_org g p).mpr (gr_origin g).1)
    (ex_live_e sym step) loc)
  refine ⟨sym,step,ax,?_,?_⟩
  · intro x
    obtain ⟨y,D,d,xy,ey⟩ := g.2.2.2.1 x
    exact ⟨y,D,po_bridge g d,xy,(po_ali g p).mpr ey⟩
  obtain ⟨f,y,D,nf,q,d,fy,ey,c⟩ := g.2.2.2.2
  obtain ⟨T,r,inc⟩ := rb_saturate g.1 (ge_turn g.1 live ne g.2.2.1 d c)
  have a := po_rotate g r
  exact ⟨f,y,T,fun z => nf ((po_org g p).mp z),(po_quiet g p).mpr q,
    ⟨a.1,a.2.1,a.2.2.1⟩,inc _ _ fy,(po_ali g p).mpr ey,ge_diag hit a⟩

#print axioms po_fix
#print axioms po_bridge
#print axioms po_rotate
#print axioms po_step
#print axioms po_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
