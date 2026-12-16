import ReturnFrameRead
import ReturnFrameTransfer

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

/-- A paired motion respects negation by linearity. This does not
assume that arbitrary paired actions commute with each other. -/
theorem cf_compare (g : cf_seed Q e o M) (d : sc_pair Q U V)
    (xu : U x u) (yv : V y v) :
    po_flip Q o x y ↔ po_flip Q o u v := by
  have p := cf_opposite g
  obtain ⟨a,ya⟩ := p.1.1.1 y
  obtain ⟨b,ab⟩ := d.2.1.1 a
  have neg : po_neg Q o v b :=
    cf_linear g (sc_swap g.1 d) yv ab (cf_pair g (sc_swap g.1 d)).2 ya
  exact (cf_read g p ya).trans ((d.2.2 xu ab).trans (cf_read g p neg).symm)

/-- Conjugating the column motion and then reading the inverse
    column change recovers exactly the same pair, even on repeated names. -/
theorem cf_pairs (g : cf_seed Q e o M) (p : po_map Q o) :
    sc_pair (po_flip Q o) U V ↔ sc_pair Q U V := by
  constructor
  · intro h
    have t := mi_conjugate g.1 p.1 h
    refine ⟨t.1,(mi_line g.1 p.1).mp h.2.1,?_⟩
    intro x y u v xu yv
    obtain ⟨a,ya⟩ := p.1.1.1 y
    obtain ⟨b,vb⟩ := p.1.1.1 v
    have q := cf_compare g t xu
      (show Chain (Chain (Reverse (po_neg Q o)) V) (po_neg Q o) a b from
        ⟨v,⟨y,ya,yv⟩,vb⟩)
    exact (cf_read g p (p.2 ya)).symm.trans (q.trans (cf_read g p (p.2 vb)))
  intro h
  exact ⟨(mi_line g.1 p.1).mpr h.1,(mi_line g.1 p.1).mpr h.2.1,
    fun a b => cf_compare g h a b⟩

/-- The changed step is the old displacement after reversal of the
    input. In particular the image of zero is unchanged. -/
theorem cf_step (g : cf_seed Q e o M) :
    ex_shift (po_flip Q o) e o (Chain (po_neg Q o) M) := by
  have p := cf_opposite g
  obtain ⟨j,oo⟩ := cf_neg_parallel g
  have t := chain_parallel j g.2.1.1
  refine ⟨⟨t.total,t.onto,?_⟩,⟨_,oo,g.2.1.2.1⟩,?_⟩
  · intro k _ _ _ _ nk xu yv
    exact (cf_same g p).trans ((t.compare (fun z => nk ((cf_org g p).mpr z)) xu yv).trans
      (cf_same g p).symm)
  rintro x y ⟨u,xu,uy⟩
  rcases g.2.1.2.2 u y uy with ue|⟨v,rv,yv⟩
  · obtain ⟨a,ea⟩ := p.1.1.1 e
    exact .inl ⟨a,ea,(p.1.2.2 (p.2 xu) ea).mp ue⟩
  obtain ⟨a,va,ra⟩ := cf_radial g p rv
  exact .inr ⟨a,(cf_ray g p).mpr ra,v,p.2 va,yv⟩

/-- Each recovered transverse trial works under the opposite incidence. -/
theorem cf_turn_change (g : cf_seed Q e o M) (turns : co_turns Q e o) :
    co_turns (po_flip Q o) e o := by
  have p := cf_opposite g
  exact cf_flip_turns (cf_empty g).2 p (fun _ _ => cf_ray g p)
    (fun _ _ => cf_ali g p) (fun _ _ => cf_quiet g p) (fun _ => cf_org g p)
    (fun _ _ => cf_pairs g p) turns

/-- A loop at the mark forces the corrected step to be translation
by the mark. The correction is the recovered additive inverse. -/
theorem cf_loop_step (g : cf_seed Q e o M) (loop : Q e e)
    (move : Chain (po_neg Q o) M x y) (sum : IntrinsicSum Q e x z) :
    SameRow Q y z := by
  obtain ⟨u,xu,uy⟩ := move
  obtain ⟨p,oo⟩ := cf_neg_parallel g
  obtain ⟨r,oe,_⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  obtain ⟨t,to'⟩ := g.2.1.1.onto o
  have te := (g.2.1.2.2 t o to').resolve_right (fun ⟨a,_,oa⟩ => (cf_empty g).1 a oa)
  obtain ⟨a,ea⟩ := p.total e
  exact cf_rigid_contact g g.2.1.1 (chain_parallel p r) g.2.1.2.1
    ⟨o,oo,oe⟩ to' (show Chain (po_neg Q o) (IntrinsicSum Q e) e o from ⟨a,ea,ea⟩)
    te loop uy ⟨x,cf_neg_symm g xu,sum⟩

theorem cf_loop_base (g : cf_seed Q e o M) (turns : co_turns Q e o)
    (loop : Q e e) : uc_base (po_flip Q o) e o (Chain (po_neg Q o) M) := by
  refine ⟨cf_sym g (cf_opposite g),cf_step g,?_,cf_turn_change g turns⟩
  intro x _ xx
  obtain ⟨p,_,free⟩ := cf_translate g (ex_live_e g.1 g.2.1)
  obtain ⟨z,s⟩ := p.total x
  exact free x z s (cf_loop_step g loop xx s)

#print axioms cf_compare
#print axioms cf_pairs
#print axioms cf_step
#print axioms cf_turn_change
#print axioms cf_loop_step
#print axioms cf_loop_base
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
