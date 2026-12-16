import ReturnCutRecord
import ReturnCutModels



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


/-- The independent reading on the unit diagonal ends at its own label. -/
theorem sh_diagonal_stop (s : OrbitSource K e f o) (read : JointRead K e f o e e t) :
    TableReturnTo (Links K) K e f o t := by
  have d := s.diagonal
  have p := d.1.spine
  have direct := (joint_direct p s.site.1 d.1.contact e e t).mp read
  obtain ⟨_,_,_,l,stop,u,run⟩ := (direct_observe p K e e t).mp direct
  obtain rfl := entry_unique p u l
  exact (run.same_factors p d.order).symm ▸ stop

/-- One-sided reproduction at a single cell suffices. The table
    supplies the stopping predicate in the full path equation. -/
theorem sh_once : ReturnsAt K e f o ↔
    ProbeFrame K e f o ∧ OrbitSeparated K e ∧
    PathEquation K e f o (K e e) ∧
    ∀ t, K e e t → JointRead K e f o e e t := by
  constructor
  · intro r
    exact ⟨r.source.1,r.orbitSeparated,r.source.self_read,fun t => (r.read e e t).mp⟩
  rintro ⟨frame,sep,g,recheck⟩
  obtain ⟨_,_,_,_,_,_,t,_,_,hit,_⟩ := g.productive.mp frame.1.populated
  obtain ⟨_,_,_,_,_,_,stop,_⟩ := recheck t hit
  have s : OrbitSource K e f o := ⟨frame,sep,stop_thin g.rows stop,_,g⟩
  have good := fun z k => sh_diagonal_stop s (recheck z k)
  obtain ⟨_,_,_,one⟩ := s.diagonal.1.unique_return
  exact orbit_selection.mpr ⟨s,⟨t,hit,good t hit⟩,fun u v a b =>
    (one u (good u a)).trans (one v (good v b)).symm⟩

/-- A shared label certifies that the independent table is included,
    even if the old diagonal has additional labels. -/
theorem sh_shared (s : OrbitSource K e f o) :
    (∃ t, K e e t ∧ JointRead K e f o e e t) ↔ Subtable (Renew (Links K) e f o) K := by
  have d := s.diagonal
  constructor
  · rintro ⟨t,k,read⟩
    exact d.return_iff.mp ⟨t,k,sh_diagonal_stop s read⟩
  intro sub
  obtain ⟨_,t,cell,_⟩ := renew_returning d.tests
  have p := d.1.spine
  have a := d.1.contact
  exact ⟨t,sub _ _ _ cell,(joint_direct p s.site.1 a e e t).mpr
    ((direct_observe p K e e t).mpr
      ((observe_renew p a d.1.edges d.1.probes e e t).mpr cell))⟩

/-- Reconstruct a source even when a cell has multiple values.
    Only labels with identical occurrences need indistinguishable rows. -/
theorem sh_roles_source (g : DiagonalClosed (Links K) K e f o)
    (roles : ∀ {x y}, Role K x y → SameRow (Links K) x y) :
    OrbitSource K e f o := by
  have p := g.1.spine
  have keep := g.1.probes
  have axis : AxisOrbit K e o := by
    obtain ⟨r,eq⟩ := tests_return g.tests
    constructor
    · intro x h
      rcases r.1.2.2.1.1 x ((aligned_change eq e x).mp h) with same|⟨M,N,m,k⟩
      · exact .inl same
      have b := (pencil_data_iff.mpr r.datum).motion
      have v : Equivalent (KernelEdges (Dual (Links K) e true)) (Links K) :=
        fun x y => (datum_links r.datum x y).symm.trans (eq x y).symm
      refine .inr ⟨M,N,⟨power_line_along eq.reverse m.1,
        power_line_along eq.reverse m.2.1,?_⟩,k⟩
      intro x y u w xu yw z
      exact ⟨keep _ _ _ _ (probes_under v (motion_probes b ((total_action r.datum).mp m) xu yw)) z,
        keep _ _ _ _ (probes_under v (motion_probes b ((total_action r.datum).mp m.swap) yw xu)) z⟩
    intro x y a b
    have rx := (p.aligned_axis x).mp a.aligned
    exact (p.pencil rx (a.live p.unit) y).mpr ((p.aligned_axis y).mp b.aligned)
  have sep : OrbitSeparated K e := by
    intro x y a b close
    apply (axis.2 x y a b).resolve_right
    intro no
    exact a.live p.unit (fun z h => close (fun eq => no ⟨z,h,eq ▸ h⟩))
  have rotate (x : X) : ∃ D y, ProbeSymmetry (Links K) D ∧ D x y ∧ Aligned (Links K) e y := by
    have ref := (renew_output g.tests).1
    obtain ⟨D,y,m,_,xy,ry,_⟩ := ref.2.2.2.2.2.1 x
    exact ⟨D,y,(ref.symmetries D).mp m,xy,y,ry,fun _ => Iff.rfl⟩
  have raw : RawOrient K e := by
    intro x
    obtain ⟨T,y,m,xy,ay⟩ := rotate x
    exact ⟨y,T,m.coupled,xy,ay⟩
  obtain ⟨_,_,_,_,_,hit⟩ := g.1.contact
  obtain ⟨D,swap,ef,fe⟩ := probe_exchange p
  have frame : ProbeFrame K e f o :=
    ⟨⟨⟨_,_,hit⟩,fun all => p.origin o (all o o)⟩,axis.1,raw,D,swap.coupled,ef,fe⟩
  have lift {M} (m : ProbeSymmetry (Links K) M) : Transport K M :=
    ⟨m.1,m.2.1,fun a b => keep _ _ _ _ (m.2.2 a b)⟩
  have orient : Orient K e := by
    intro x
    obtain ⟨T,y,m,xy,ay⟩ := rotate x
    exact ⟨y,⟨T,lift m,xy⟩,ay⟩
  have coupled : Coupled K D := swap.coupled
  have trial : Trial K e f o :=
    ⟨g.1.unit,p.origin,axis,orient,D,lift swap,ef,fe,fun _ _ _ _ _ => coupled.stable⟩
  have row {x y : X} (v : Variation K e f x y) : SameRow (Links K) x y :=
    v.elim roles (fun h => p.separate h.1 h.2)
  have motion : Transport K (Variation K e f) :=
    ⟨fun x => ⟨_,variation_self K e f x⟩,fun x => ⟨_,variation_self K e f x⟩,
      fun l r => keep _ _ _ _ (total_probe_rows links_swap (row l) (row r))⟩
  have sat := saturated_restore (L:=RawPath K e f o (K e e)) motion
    (fun _ _ _ _ => path_rows e f o (K e e))
  refine ⟨frame,sep,p.thin,K e e,?_⟩
  exact fun x y z => (g.1.2.2.2 x y z).trans
    (((path_evolve p trial (K e e) x y z).symm).trans (sat x y z).symm)

/-- Adding the quadratic readings to a returning table preserves
    incidence and every transport. The cubic diagonal label survives,
    but the enlarged table fails whole comparison at every frame. -/
theorem sh_shared_gap (r : ReturnsAt K e f o) :
    ∃ L, Equivalent (Links K) (Links L) ∧
      (∀ D, Transport K D ↔ Transport L D) ∧ Subtable K L ∧ ¬ Subtable L K ∧
      ProbeFrame L e f o ∧ OrbitSeparated L e ∧ PathEquation L e f o (L e e) ∧
      (∃ t, L e e t ∧ JointRead L e f o e e t) ∧ ¬ WholeComparison L := by
  have d := r.source.diagonal.tests
  have p := r.spine
  have ops := Seed.moves p.incidence p.moves
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨h,two⟩ := ops.sum_exists p.origin re re
  obtain ⟨j,three⟩ := ops.sum_exists p.origin two.1 re
  let L := TwoPowers (Links K) e f o h j
  have old := (two_return d two three).1.1.1
  have eq : Equivalent (Links K) (Links L) := fun x y =>
    ⟨fun k => .inl ((old.edges x y).mp k),fun k =>
      k.elim (old.edges x y).mpr (fun l => p.symmetric ((old.edges y x).mpr l))⟩
  have dl := move_tests d eq
  have q := dl.1.geometry.spine
  have add := p.incidence.projective_plus p.moves
  have add' := q.incidence.projective_plus q.moves
  have two' := (add' _ _ _).mp ((eq.plus _ _ _ _).mp ((add _ _ _).mpr two))
  have three' := (add' _ _ _).mp ((eq.plus _ _ _ _).mp ((add _ _ _).mpr three))
  have graph : Agree L (PowerUnion (Links L) e f o (fun u => u=h ∨ u=j)) :=
    fun x y z => (or_congr (power_index_along d eq h x y z)
      (power_index_along d eq j x y z)).trans (two_powers_union _ e f o h j x y z)
  have degrees := two_degrees dl.1.geometry.spine two' three'
  have diag := union_diagonal dl degrees graph
  have s : OrbitSource L e f o := sh_roles_source diag (by
    intro x y role
    obtain rfl := mixed_role d two three role
    exact fun _ => Iff.rfl)
  have shared := (sh_shared s).mpr (diag.return_iff.mp
    ((union_return_iff dl two' three' degrees graph).mpr (.inr rfl)))
  obtain ⟨t,u,lt,lu,ne,miss⟩ := two_labels d two three
  have sub := (renew_observed d).least (two_return d two three).1
  refine ⟨L,eq,fun D => (r.source.transport_probes D).trans
      (mixed_symmetries d two three D).symm,
    fun x y z k => sub x y z ((r.observed.renew x y z).mp k),
    fun back => miss ((r.observed.renew e e t).mp (back e e t lt)),
    s.1,s.2.1,s.self_read,shared,?_⟩
  intro whole
  obtain ⟨_,_,_,result⟩ := comparison_one.mp whole
  exact ne (datum_functional result.datum e e t u lt lu)

/-- A concrete failure of the existential replacement for sh_once. -/
theorem sh_some_fails :
    ∃ (X : Type) (L : X → X → X → Prop) (e f o : X),
      ProbeFrame L e f o ∧ OrbitSeparated L e ∧ PathEquation L e f o (L e e) ∧
      (∃ t, L e e t ∧ JointRead L e f o e e t) ∧ ¬ ReturnsAt L e f o := by
  obtain ⟨X,K,_,e,f,o,_,r,_,_⟩ := kc_countable
  obtain ⟨L,_,_,_,_,frame,sep,g,read,no⟩ := sh_shared_gap r
  exact ⟨X,L,e,f,o,frame,sep,g,read,fun v => no (datum_full v.datum)⟩

#print axioms sh_diagonal_stop
#print axioms sh_once
#print axioms sh_shared
#print axioms sh_roles_source
#print axioms sh_shared_gap
#print axioms sh_some_fails
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
