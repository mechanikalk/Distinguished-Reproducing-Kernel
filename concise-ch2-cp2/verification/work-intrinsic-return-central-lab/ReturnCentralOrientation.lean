import ReturnCentralDatum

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

variable {x' y' t' s' : Y}

/-- A paired image of a reading t with value s witnesses a t = s a
for the incoming ray scalar a. -/
theorem zcn_change (p : Spine Q e f o) (anc : Anchor Q e)
    (m : sc_pair Q A B) (ea : A e a) (xu : A x u) (yv : B y v)
    (pair : Projective.pairing Q e x y t) (moved : Projective.pairing Q e u v i)
    (at' : Times Q e f a t z) : Times Q e f i a z := by
  have n := sc_swap (fun _ _ => p.symmetric) m
  obtain ⟨b,eb⟩ := n.1.1 e
  obtain ⟨c,ce⟩ := m.1.2.1 e
  have bc := rs_adjoint p anc n eb ce
  have ca := rs_reverse_unit p (sc_product p m ea bc.1 ce)
  obtain ⟨w,wc⟩ := p.product (product_axis at') bc.1
  have read := pair_move p (sc_parallel p m) (sc_parallel p n)
    (sc_fixed p m) (sc_fixed p n) ea eb bc xu yv pair at' wc
  exact pair_unique p read moved ▸ p.inverse_undo_right ca wc

/-- A simultaneous motion need only retain the unordered pair of
readings. The recovered square roots force the orientation. -/
theorem zcn_unordered (g : uc_base Q e o M) (d : Bridge Q R F) (de : F e E) (dz : F o O)
    (sep : ∀ a b, SameRow R a b → a=b) (distinct : DistinctAxis Q e)
    (p : Spine R E I O) (anc : Anchor R E) (dx : F x x') (dy : F y y')
    (pair : Projective.pairing R E x' y' t') (rev : Projective.pairing R E y' x' s')
    (m : NormsCentral R E I)
    (keep : ∀ A, sc_pair Q A A → ∀ u v, A x u → A y v →
      ent_same Q x y u v ∨ ent_same Q y x u v) : ScalarCentre R E I t' := by
  refine fun {_ _} h => zph_centre p m pair.1 ?_ h
  intro a b ab unit
  refine zph_units p m (fun _ => uc_roots g d de dz sep p) (pair_hermitian p pair rev)
    ?_ ab unit
  intro k l z kl one kt
  have axis := rs_orbit_map d de dz sep (uc_initial g)
  obtain ⟨L,n,ek⟩ := rs_common p anc axis ⟨_,kl,one⟩
  obtain ⟨u',xu⟩ := n.1.1 x'
  obtain ⟨v',yv⟩ := n.1.1 y'
  obtain ⟨u,du⟩ := d.right u'
  obtain ⟨v,dv⟩ := d.right v'
  rcases keep _ (ir_pair d.flip n) u v ⟨_,_,dx,du,xu⟩ ⟨_,_,dy,dv,yv⟩ with hit|hit
  · exact .inl (zcn_change p anc n ek xu yv pair
      ((zcn_value g d de sep distinct p dx dy du dv pair).mp hit) kt)
  exact .inr (zcn_change p anc n ek xu yv pair
    ((zcn_value g d de sep distinct p dy dx du dv rev).mp hit) kt)

/-- On the chart, the unordered test and symmetry of the moved
diagonals imply exact return of the whole table. -/
theorem zcn_process (g : uc_base Q e o M) (asym : ¬ ent_same Q x y y x)
    (keep : ∀ A, sc_pair Q A A → ∀ u v, A x u → A y v →
      ent_same Q x y u v ∨ ent_same Q y x u v)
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
    zcn_unordered g d de dz sep distinct p anc dx dy pair rev m keep h
  refine uc_edges.mpr ⟨g,(uc_chart_iff g d de dz sep p anc).mpr ?_⟩
  exact fun {_ _ _} h => centre_abelian p m (pair_hermitian p pair rev) ne c h

#print axioms zcn_change
#print axioms zcn_unordered
#print axioms zcn_process
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint

