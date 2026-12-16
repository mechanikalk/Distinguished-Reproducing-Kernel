import ReturnEntryArithmetic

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

variable {x' y' u' v' t' : Y}

/-- On a separated chart before any cyclic test, an equality of
readings is precisely an equality of Hermitian values. -/
theorem zcn_value (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (dx : F x x') (dy : F y y') (du : F u u') (dv : F v v')
    (pair : Projective.pairing R E x' y' t') :
    ent_same Q x y u v ↔ Projective.pairing R E u' v' t' := by
  have h := (cpx_marked.mpr (oc_backward (cf_plain g))).1
  have axis : DistinctAxis R E := fun _ row => sep _ _ row
  obtain ⟨t,k⟩ := ent_total h y x
  obtain ⟨r,dt⟩ := d.left t
  have tr := (ir_carry_pairing distinct axis d de dx dy dt).mp ((ent_pairing g).mp k)
  obtain rfl := pair_unique p tr pair
  apply Iff.trans _ (ir_carry_pairing distinct axis d de du dv dt)
  apply Iff.trans _ (ent_pairing g)
  constructor
  · intro hit
    exact ⟨k.1,ent_equiv.2.2 _ _ _ _ _ _ (ent_flip h (ent_equiv.2.1 _ _ _ _ hit)) k.2⟩
  intro val
  exact ent_flip h (ent_equiv.2.2 _ _ _ _ _ _ k.2 (ent_equiv.2.1 _ _ _ _ val.2))

/-- Transport a Hermitian entry by a pair of line motions. Its exact
return is commutation with the first scalar. No normality is used. -/
theorem zcn_rotate (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q A B) (ea : A e a) (xu : A x u) (yv : B y v)
    (pair : Projective.pairing Q e x y t) :
    Projective.pairing Q e u v t ↔ CommutesAt Q e f a t := by
  have n := sc_swap (fun _ _ => p.symmetric) m
  obtain ⟨b,eb⟩ := n.1.1 e
  obtain ⟨c,ce⟩ := m.1.2.1 e
  have bc := rs_adjoint p anc n eb ce
  have ac := sc_product p m ea bc.1 ce
  have ca := rs_reverse_unit p ac
  obtain ⟨w,aw⟩ := p.product (product_axes ac).1 pair.1
  obtain ⟨z,wc⟩ := p.product (product_axis aw) bc.1
  have moved := pair_move p (sc_parallel p m) (sc_parallel p n)
    (sc_fixed p m) (sc_fixed p n) ea eb bc xu yv pair aw wc
  constructor
  · intro uv
    obtain rfl := pair_unique p moved uv
    exact ⟨w,aw,p.inverse_undo_right ca wc⟩
  rintro ⟨_,aw',ta⟩
  obtain rfl := p.incidence.rays.single aw aw'
  exact p.incidence.rays.single wc (p.inverse_undo_right ac ta) ▸ moved

/-- Each norm value is read at a radial diagonal. -/
theorem zcn_diagonal (p : Spine Q e f o) (norm : SquareValue Q e f t) :
    ∃ x, Radial Q e x ∧ Projective.pairing Q e x x t := by
  obtain ⟨x,y,xy,prod⟩ := norm
  have grid := p.row_zero xy.radial
  exact ⟨x,xy.radial,pair_grid p grid grid xy (adjoint_zero p) prod
    (p.times_zero_left (zero_axis p.origin))
    ((Seed.moves p.incidence p.moves).plus_zero (product_axis prod) p.origin)⟩

#print axioms zcn_value
#print axioms zcn_rotate
#print axioms zcn_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

