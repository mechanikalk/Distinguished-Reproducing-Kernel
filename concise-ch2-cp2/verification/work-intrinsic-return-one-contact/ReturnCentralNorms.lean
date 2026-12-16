import ReturnCentralOne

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

/-- An entry n is self-adjoint before transport. If a paired motion
with first scalar a sends it to any self-adjoint value, a* a and n
commute. No equality of the two readings is required. -/
theorem zcn_preserve (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q A B) (ea : A e a) (xu : A x u) (yv : B y v)
    (aa : Adjoint Q e f a l) (la : Times Q e f l a h)
    (pair : Projective.pairing Q e x y t) (real : Adjoint Q e f t t)
    (moved : Projective.pairing Q e u v i) (fixed : Adjoint Q e f i i) :
    CommutesAt Q e f h t := by
  have n := sc_swap (fun _ _ => p.symmetric) m
  obtain ⟨b,eb⟩ := n.1.1 e
  obtain ⟨c,ce⟩ := m.1.2.1 e
  have bc := rs_adjoint p anc n eb ce
  have ca := rs_reverse_unit p (sc_product p m ea bc.1 ce)
  obtain ⟨w,at'⟩ := p.product aa.radial real.1
  obtain ⟨z,wc⟩ := p.product (product_axis at') bc.1
  have read := pair_move p (sc_parallel p m) (sc_parallel p n)
    (sc_fixed p m) (sc_fixed p n) ea eb bc xu yv pair at' wc
  obtain rfl := pair_unique p read moved
  have ia := p.inverse_undo_right ca wc
  obtain ⟨_,tl⟩ := p.product real.1 aa.1
  obtain ⟨_,li⟩ := p.product aa.1 fixed.1
  obtain rfl := adjoint_unique p (aa.product p real at' tl) (fixed.product p aa ia li)
  obtain ⟨_,ht⟩ := p.product (product_axis la) real.1
  have right := p.associate li ia (commute_reassociate p la at' ht)
  exact ⟨_,ht,commute_reassociate p tl la right⟩

/-- Check the symmetry of transported diagonal entries along a
single ray. Transport may change the value. -/
theorem zcn_norms (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E) (dz : F o O)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (anc : Anchor R E)
    (sym : ∀ A B, sc_pair Q A B → ∀ x u v, Radial Q e x →
      A x u → B x v → ent_same Q u v v u) : NormsCentral R E I := by
  apply norms_central p
  intro a b c k h t z ac bk ah bt ht
  obtain ⟨x',rx',pair⟩ := zcn_diagonal p ⟨b,k,bk,bt⟩
  obtain ⟨x,dx,_,rx⟩ := d.flip.ray de rx'
  have axis := rs_orbit_map d de dz sep (uc_initial g)
  rcases ct_partner axis ac.1 with rfl|⟨L,W,m,ec⟩
  · obtain rfl := p.incidence.rays.single ah (p.times_zero_right ac.radial)
    exact p.incidence.rays.single (p.times_zero_left pair.1) ht ▸ p.times_zero_right pair.1
  obtain ⟨u',xu⟩ := m.1.1 x'
  obtain ⟨v',xv⟩ := m.2.1.1 x'
  obtain ⟨u,du⟩ := d.right u'
  obtain ⟨v,dv⟩ := d.right v'
  have seen := sym _ _ (ir_pair d.flip m) x u v rx ⟨_,_,dx,du,xu⟩ ⟨_,_,dx,dv,xv⟩
  obtain ⟨_,_,moved,_⟩ := pair_value p u' v'
  have fixed := (zcn_fixed g d de sep distinct p du dv moved).mp seen
  obtain ⟨_,ht',th⟩ := zcn_preserve p anc m ec xu xv (ac.reverse p) ah pair
    (bk.product p (bk.reverse p) bt bt) moved fixed
  exact p.incidence.rays.single ht' ht ▸ th

/-- One asymmetric entry and one radial family of unoriented
diagonal tests suffice to force the entire product condition. -/
theorem zcn_join (g : uc_base Q e o M) (asym : ¬ ent_same Q x y y x)
    (keep : ∀ A, sc_pair Q A A → ∀ u v, A x u → A y v → ent_same Q x y u v)
    (sym : ∀ A B, sc_pair Q A B → ∀ w u v, Radial Q e w →
      A w u → B w v → ent_same Q u v v u) : uc_process Q e o M := by
  obtain ⟨Y,R,F,E,I,O,d,sep,distinct,de,dz,p,anc⟩ := uc_plane g
  obtain ⟨x',dx⟩ := d.left x
  obtain ⟨y',dy⟩ := d.left y
  obtain ⟨t,_,pair,_⟩ := pair_value p x' y'
  obtain ⟨s,_,rev,_⟩ := pair_value p y' x'
  have ne : t ≠ s := fun eq => asym
    ((zcn_value g d de sep distinct p dx dy dy dx pair).mpr (eq.symm ▸ rev))
  have m : NormsCentral R E I := zcn_norms g d de dz sep distinct p anc sym
  have c : ScalarCentre R E I t := fun h =>
    zcn_units g d de dz sep distinct p anc dx dy pair m keep h
  refine uc_edges.mpr ⟨g,(uc_chart_iff g d de dz sep p anc).mpr ?_⟩
  exact fun {_ _ _} h => centre_abelian p m (pair_hermitian p pair rev) ne c h

#print axioms zcn_preserve
#print axioms zcn_norms
#print axioms zcn_join
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

