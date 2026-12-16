import ReturnArithmeticOrigin
import ReturnArithmeticAction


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

variable {A B C G H J P T U V : X → X → Prop} {S : X → Prop}
variable {Y : Type} {R : Y → Y → Prop} {F : X → Y → Prop} {E I O : Y}
variable {L : X → X → X → Prop}

/-- Additive laws with an exact inverse in IntrinsicSum. Arbitrary probes
    may use different names for the output row of that inverse. -/
structure ag_laws (Q : X → X → Prop) (o : X) : Prop where
  origin : Origin Q o
  slides : Generation.Slides Q
  four : Four Q
  reversible : Seed.Reversible Q (IntrinsicSum Q)
  single : ∀ {x y z w}, IntrinsicSum Q x y z → IntrinsicSum Q x y w → SameRow Q z w
  assoc : ∀ {x y z a b u v}, IntrinsicSum Q x y a → IntrinsicSum Q y z b →
    IntrinsicSum Q a z u → IntrinsicSum Q x b v → SameRow Q u v
  comm : ∀ {x y u v}, IntrinsicSum Q x y u → IntrinsicSum Q y x v → SameRow Q u v
  cancel : ∀ {x y z u v}, IntrinsicSum Q x y u → IntrinsicSum Q x z v →
    SameRow Q u v → SameRow Q y z
  inverse : ∀ x, ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o
  slide : ∀ {x k}, ¬ Origin Q k → Same Q k o x → ∃ M, Slide Q k M ∧ M o x
  agreement : ∀ {T U : X → X → X → Prop} {x y z w},
    ProbeSum Q T → ProbeSum Q U → T x y z → U x y w → SameRow Q z w
  common_inverse : ∀ x, ∃ y, ∀ {T : X → X → X → Prop}, ProbeSum Q T →
    (∃ z, T x y z ∧ SameRow Q z o) ∧ (∃ z, T y x z ∧ SameRow Q z o)

theorem ag_rows (w : rw_marked Q e o f M D P)
    (xa : SameRow Q x a) (yb : SameRow Q y b) (zc : SameRow Q z c) :
    IntrinsicSum Q x y z ↔ IntrinsicSum Q a b c :=
  ir_carry_sum (dc_rows w.1) xa yb zc

theorem ag_group (w : rw_marked Q e o f M D P) (sl : Generation.Slides Q)
    (ff : Generation.Four Q) : ag_laws Q o := by
  have zero := ra_origin w
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho sl ff
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,t⟩ := rev.total y x
    have row := four_comm ff zero rev.toProbeSum v t
    exact ⟨y,v,(ag_rows w am_refl am_refl row).mpr t⟩
  have read {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : ∃ z, T x y z ∧ SameRow Q z o := by
    obtain ⟨z,g⟩ := t.total x y
    exact ⟨z,g,Generation.intrinsic_single ho ff ⟨_,t,g⟩ v⟩
  refine ⟨zero,sl,ff,rev,fun s t => Generation.intrinsic_single ho ff s t,
    fun a b u v => four_assoc ff zero rev.toProbeSum a b u v,
    fun s t => four_comm ff zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho ff h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun t _ => eq t) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (w.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (w.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide ff zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨read t u,read t v⟩⟩

theorem ag_classify (w : rw_marked Q e o f M D P) (x : X) :
    Origin Q x ∨ ∃ k, Q x k := by
  have decide := pmx_decide w.1 (ra_step w) w.2.2.2.1
  have d := w.2.2.2.2.1
  obtain ⟨a,xa⟩ := d.left x
  rcases decide x with ⟨k,_,h⟩|ex
  · exact .inr ⟨k,h⟩
  rcases decide a with ⟨b,_,h⟩|ea
  · obtain ⟨k,kb⟩ := d.right b
    exact .inr ⟨k,(d.edge xa kb).mpr h⟩
  have fx := sn_move_quiet d.flip w.2.2.2.2.2.1 xa ea
  have z := ra_origin w
  have same := ra_joint w x o ex fx (fun t _ => z t) (fun t _ => z t)
  exact .inl (fun t h => z t ((same t).mp h))

/-- An arbitrary probe can insist on a specific representative a of the
    zero row when adding two live inputs. The identity law is unaffected. -/
theorem ag_select (w : rw_marked Q e o f M D P) (laws : ag_laws Q o) (za : Origin Q a) :
    ProbeSum Q (fun x y z => IntrinsicSum Q x y z ∧
      (¬ Origin Q x → ¬ Origin Q y → Origin Q z → z=a)) := by
  have rev := laws.reversible
  constructor
  · intro x y
    obtain ⟨z,v⟩ := rev.total x y
    rcases ag_classify w z with hz|⟨k,zk⟩
    · have row : SameRow Q z a := fun t =>
        ⟨fun g => (hz t g).elim,fun g => (za t g).elim⟩
      exact ⟨a,(ag_rows w am_refl am_refl row).mp v,fun _ _ _ => rfl⟩
    exact ⟨z,v,fun _ _ zero => (zero k zk).elim⟩
  · intro u hu x
    exact ⟨⟨(rev.zero hu x).1,fun live => (live hu).elim⟩,
      ⟨(rev.zero hu x).2,fun _ live => (live hu).elim⟩⟩
  exact fun nk x y s t => rev.compatible nk x y s.1 t.1

/-- The last field of SumLaws fixes one literal output across every
    probe. With one live input this forces uniqueness of the origin name. -/
theorem ag_pin (w : rw_marked Q e o f M D P) (s : SumLaws Q o)
    (a : X) (za : Origin Q a) : a=o := by
  have law := ag_group w s.slides s.four
  have live := pmx_live w.1 (ra_step w)
  obtain ⟨y,all⟩ := s.common_inverse e
  have u := (all (ag_select w law za)).1
  have ny : ¬ Origin Q y := fun zero =>
    live ((dc_rows w.1).origin (s.single (s.reversible.zero zero e).2 u.1) |>.mpr s.origin)
  exact (u.2 live ny s.origin).symm

theorem ag_named (w : rw_marked Q e o f M D P) (s : ag_laws Q o) :
    SumLaws Q o ↔ ∀ a, Origin Q a → a=o := by
  refine ⟨ag_pin w,?_⟩
  intro pin
  have at_zero {T : X → X → X → Prop} {x y : X}
      (r : ∃ z, T x y z ∧ SameRow Q z o) : T x y o := by
    obtain ⟨z,t,row⟩ := r
    have eq := pin z (fun k h => s.origin k ((row k).mp h))
    exact eq ▸ t
  refine ⟨s.origin,s.slides,s.four,s.reversible,s.single,s.assoc,s.comm,s.cancel,
    s.inverse,s.slide,s.agreement,?_⟩
  intro x
  obtain ⟨y,u⟩ := s.common_inverse x
  exact ⟨y,fun t => ⟨at_zero (u t).1,at_zero (u t).2⟩⟩

/-- A paired motion transports an admissible addition probe to another
    such probe. It need only preserve the zero row. -/
theorem ag_linear (w : rw_marked Q e o f M D P) (p : sc_pair Q H J)
    (xa : H x a) (yb : H y b) (zc : H z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c := by
  have graph := sx_graph w.1 (ra_origin w) (pmx_live w.1 (ra_step w))
  have m := parallel_under graph.reverse (sc_link w.1 graph p).parallel
  obtain ⟨U,h,t⟩ := s
  let R := fun a b c => ∃ x y z, H x a ∧ H y b ∧ H z c ∧ U x y z
  refine ⟨R,⟨?_,?_,?_⟩,x,y,z,xa,yb,zc,t⟩
  · intro i j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    obtain ⟨l,uv⟩ := h.total u v
    obtain ⟨k,lk⟩ := m.total l
    exact ⟨k,u,v,l,ui,vj,lk,uv⟩
  · intro i hi j
    obtain ⟨u,ui⟩ := m.onto i
    obtain ⟨v,vj⟩ := m.onto j
    have pair := h.zero ((sc_origin p ui).mpr hi) v
    exact ⟨⟨u,v,v,ui,vj,vj,pair.1⟩,⟨v,u,v,vj,ui,vj,pair.2⟩⟩
  rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,r,g⟩ ⟨_,_,_,u',v',r',g'⟩
  exact (m.compare nk r r').mp
    (h.compatible nk ((m.compare nk u u').mpr dx) ((m.compare nk v v').mpr dy) g g')

/-- Left multiplication distributes over the intrinsic sum on all rows,
    including when the multiplier is another name for zero. -/
theorem ag_distrib (w : rw_marked Q e o f M D P) (s : IntrinsicSum Q x y z)
    (xu : am_mul Q e o a x u) (yv : am_mul Q e o a y v) (zt : am_mul Q e o a z t) :
    IntrinsicSum Q u v t := by
  rcases xu with ⟨ao,uo⟩|⟨H,J,q,ea,xu⟩
  · have vo := am_congr w yv am_zero_left ao am_refl
    have to' := am_congr w zt am_zero_left ao am_refl
    obtain ⟨U,h,_⟩ := s
    exact (ag_rows w uo vo to').mpr ⟨U,h,(h.zero (ra_origin w) o).1⟩
  have p := am_exact w q
  obtain ⟨b,yb⟩ := p.1.1 y
  obtain ⟨c,zc⟩ := p.1.1 z
  have bv := am_congr w (am_of p ea yb) yv am_refl am_refl
  have ct := am_congr w (am_of p ea zc) zt am_refl am_refl
  exact (ag_rows w am_refl bv ct).mp (ag_linear w p xu yb zc s)

#print axioms ag_laws
#print axioms ag_rows
#print axioms ag_group
#print axioms ag_classify
#print axioms ag_select
#print axioms ag_pin
#print axioms ag_named
#print axioms ag_linear
#print axioms ag_distrib
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
