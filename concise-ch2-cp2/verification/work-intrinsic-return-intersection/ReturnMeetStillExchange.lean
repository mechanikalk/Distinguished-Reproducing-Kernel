import ReturnMeetStillCycle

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


/-- Swapping the labelled points exchanges the positive and quiet
classes. Its remaining class is preserved. -/
theorem mt_st_exchange (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : Generation.Parallel Q M) (ab : M a b) (ba : M b a) (xy : M x y) :
    (¬ Q x b → ¬ Q y b) ∧ (¬ Q x b → ¬ Same Q a x y) := by
  have na : ¬ Origin Q a := fun h => h a d.1
  have qb := mt_st_quiet sym d d.2.1 d.2.2.1
  have nope (p : ¬ Q x b) : ¬ Q y b ∧ ¬ Same Q a x y := by
    rcases d.2.2.2.2.2.2 x with xa|xb|q
    · have by' := (m.compare na ab xy).mp (rb_shift_meet sym d.1 xa)
      exact ⟨fun yb => d.2.2.1 ((by' b (.inr d.2.2.2.2.1)).mpr yb),
        fun h => d.2.1 ((by' a (.inl rfl)).mpr ((h a (.inl rfl)).mp xa))⟩
    · exact (p xb).elim
    have bx : Same Q a b x := fun t rt =>
      ⟨fun h => (qb _ rt h).elim,fun h => (q _ rt h).elim⟩
    have ya := ((m.compare na ba xy).mp bx a (.inl rfl)).mp d.1
    exact ⟨mt_st_disjoint sym d ya,fun h => q _ (.inl rfl) ((h a (.inl rfl)).mpr ya)⟩
  exact ⟨fun h => (nope h).1,fun h => (nope h).2⟩

/-- Conjugate the exchange to a point in the third class, then
square the product. The resulting motion cycles this direction. -/
theorem mt_st_product (sym : ∀ x y, Q x y → Q y x) (d : mt_st_dir Q a b)
    (m : Generation.Parallel Q M) (ab : M a b) (ba : M b a)
    (n : Generation.Parallel Q N) (tu : N t u) (ut : N u t)
    (tb : Q t b) (off : ¬ Q u b) :
    ∃ G, mt_st_rot Q G ∧ ∀ x y, G x y → ¬ Same Q a x y := by
  obtain ⟨v,uv⟩ := m.total u
  obtain ⟨w,vw⟩ := n.total v
  obtain ⟨z,wz⟩ := m.total w
  have wb : ¬ Q w b := fun hit =>
    (mt_st_exchange sym d m ab ba uv).2 off
      ((n.compare (fun h => h _ d.1) ut vw).mpr (mt_st_both sym d tb hit))
  have zb := (mt_st_exchange sym d m ab ba wz).1 wb
  have motion := mt_st_square sym (chain_parallel n m)
  have tz : Chain (Chain N M) (Chain N M) t z := ⟨v,⟨u,tu,uv⟩,w,vw,wz⟩
  exact ⟨_,motion,mt_st_mobile sym d motion tz (fun h => zb ((h b (.inr d.2.2.2.2.1)).mp tb))⟩

/-- Every loop and its nonloop partner can be exchanged by a
parallel motion, using the same original displacement. -/
theorem mt_st_swap (sym : ∀ x y, Q x y → Q y x) (base : mt_st_dir Q e o)
    (spin : ∀ x, ∃ D y, Bridge Q Q D ∧ D x y ∧ (y=e ∨ y=o))
    (m : Generation.Parallel Q M) (eo : M e o) (oe : M o e) (d : mt_st_dir Q a b) :
    ∃ N, Generation.Parallel Q N ∧ N a b ∧ N b a := by
  obtain ⟨D,y,h,ay,opts⟩ := spin a
  have ye := opts.resolve_right fun y0 => base.2.2.1 (y0 ▸ (h.edge ay ay).mp d.1)
  subst y
  obtain ⟨z,bz,_,rz⟩ := h.ray ay (show Radial Q a b from .inr d.2.2.2.2.1)
  have row := (base.2.2.2.2.2.1 _ rz).resolve_left fun he =>
    d.2.1 ((h.edge bz ay).mpr ((he e).mpr base.1))
  obtain ⟨T,g,fill⟩ := ex_bridge sym h
  have eb := fill _ _ _ ay (fun _ => Iff.rfl)
  have bo := fill _ _ _ bz row
  exact ⟨_,ir_parallel g.flip m,⟨e,o,eb,bo,eo⟩,⟨o,e,bo,eb,oe⟩⟩

#print axioms mt_st_exchange
#print axioms mt_st_product
#print axioms mt_st_swap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

