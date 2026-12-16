import ReturnFrameSpace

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

/-- Two live directions in the same pencil test the same projection. -/
theorem cf_four_change (g : cf_seed Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ab := sc_orbit ((s.origin o).mp ho) (gr_axes g.1 ho ne (g.2.2.1))
    (gr_orient s g.2.2.2.1) (fun h => na ((s.origin a).mpr h))
    (fun h => nb ((s.origin b).mpr h)) ((aligned_change s _ _).mp al)
  exact (s.same b x y).trans ((cm_partner_same ab _ _).trans (s.same a x y).symm)

/-- If two live directions are not aligned, their joint projection
    identifies each row. This uses a move to the initial point and
    the shortening of a two-step path of quiet directions. -/
theorem cf_four_separate (g : cf_seed Q e o M) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp ho
  have self : ¬ sx_quiet Q e e :=
    fun q => ho e (((ex_contact g.1 g.2.1 (g.2.2.1).1).2 _ _ g.2.1.2.1).mpr q)
  have detect : Detects Q a b := by
    intro u low t ut
    have nu : ¬ Origin Q u := fun h => h t ut
    have au : sx_quiet Q a u := fun v r => low v (.inl r)
    have bu : sx_quiet Q b u := fun v r => low v (.inr r)
    have n : ¬ Origin (Links (sx_edges Q e o)) u := fun h => nu ((s.origin u).mpr h)
    have ub := sc_reverse z ax rot n ((sc_transfer s).mp bu)
    exact off ((aligned_change s _ _).mpr (tr_local z (fun h => ne ((s.origin e).mpr h))
      ax rot (tr_layers s (g.2.2.1).1) (fun q => self ((sc_transfer s).mpr q))
      (fun h => na ((s.origin a).mpr h)) n ((sc_transfer s).mp au) ub))
  intro u v h k
  obtain ⟨_,p,ou⟩ := cf_move g u
  exact detects_row detect g.1 ho na nb p ou h k

/-- Translate the second row to zero and use the projection foot
    on the reference axis. This constructs a crossing for any live
    transverse direction. -/
theorem cf_four_cross (g : cf_seed Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) : Generation.Crossing Q e f := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have z := (s.origin o).mp ho
  have n : ¬ Origin (Links (sx_edges Q e o)) e := fun h => ne ((s.origin e).mpr h)
  have test (k : X) : (∃ t, Radial (Links (sx_edges Q e o)) e t ∧
      Links (sx_edges Q e o) k t) ∨ sx_quiet (Links (sx_edges Q e o)) e k :=
    (ex_decide g.1 g.2.1 (g.2.2.1).1 k).imp (fun ⟨t,r,h⟩ =>
      ⟨t,(s.radial _ _).mp r,(s _ _).mp h⟩) (sc_transfer s).mp
  have hit := (test e).resolve_right fun quiet =>
    ho e (((ex_contact g.1 g.2.1 (g.2.2.1).1).2 _ _ g.2.1.2.1).mpr
      ((sc_transfer s).mpr quiet))
  intro x y
  obtain ⟨_,p,oy⟩ := cf_move g y
  obtain ⟨u,ux⟩ := p.onto x
  obtain ⟨w,fw,uw⟩ := gr_foot z n ax rot (fun h => nf ((s.origin f).mpr h))
    ((sc_transfer s).mp ef) test n hit u
  obtain ⟨v,wv⟩ := p.total w
  exact ⟨v,(p.compare ne ux wv).mp ((s.same _ _ _).mpr uw),
    flip ((p.compare nf oy wv).mp ((s.same _ _ _).mpr fw))⟩

/-- Turning a desired direction onto the original axis and pulling
    the crossing back supplies its transverse partner. -/
theorem cf_four_partner (g : cf_seed Q e o M) (nf : ¬ Origin Q f)
    (ef : sx_quiet Q e f) (cross : Generation.Crossing Q e f) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨a,D,d,ka,ea⟩ := g.2.2.2.1 k
  have na : ¬ Origin Q a := fun z => nk ((d.origin ka).mpr z)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun z => nf ((d.origin lf).mp z),?_,?_⟩
  · intro x y
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    obtain ⟨w,uw,wv⟩ := cross u v
    obtain ⟨z,zw⟩ := d.right w
    exact ⟨z,d.flip.same ka xu zw ((cf_four_change g ne na ea _ _).mpr uw),
      d.flip.same lf zw yv wv⟩
  have ez : Same Q e o f :=
    fun t rt => ⟨fun h => (ho t h).elim,fun h => (ef t rt h).elim⟩
  have az := (cf_four_change g ne na ea o f).mpr ez
  exact sn_move_quiet d.flip ka lf (fun t r h => ho t ((az t r).mpr h))

/-- A point with two occupied original projections supplies an
    oblique direction. The new transverse pair separates the two old
    directions. No step growth or contact with a particular opposite
    point is required. -/
theorem cf_four (g : cf_seed Q e o M) : Generation.Four Q := by
  have ho := (cf_empty g).1
  have ne := ex_live_e g.1 g.2.1
  obtain ⟨f,nf,ef⟩ := g.2.2.2.2
  have cross := cf_four_cross g nf ef
  have occupied (a : X) (na : ¬ Origin Q a) : ∃ x, Q x a := by
    have r := g.2.2.1
    obtain ⟨x,ax⟩ := ((ex_classify g.1 g.2.1 r.1 (fun _ h => ct_partner r h)
      g.2.2.2.1 a).2).resolve_left (fun eq => na (eq.symm ▸ ho))
    exact ⟨x,g.1 _ _ ax⟩
  obtain ⟨x,xe⟩ := occupied e ne
  obtain ⟨y,yf⟩ := occupied f nf
  obtain ⟨k,xk,ky⟩ := cross x y
  have ke := (xk e (.inl rfl)).mp xe
  have kf := (ky f (.inl rfl)).mpr yf
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨l,nl,cut,kl⟩ := cf_four_partner g nf ef cross nk
  have s := sx_graph g.1 ho ne
  have ax := gr_axes g.1 ho ne (g.2.2.1)
  have rot := gr_orient s g.2.2.2.1
  have back {a b : X} (live : ¬ Origin Q b) (q : sx_quiet Q a b) : sx_quiet Q b a :=
    (sc_transfer s).mpr (sc_reverse ((s.origin o).mp ho) ax rot
      (fun z => live ((s.origin _).mpr z)) ((sc_transfer s).mp q))
  have first {a b : X} (q : sx_quiet Q a b) (hit : Q k b) : ¬ Aligned Q a k := by
    rintro ⟨t,r,row⟩
    exact q t r (g.1 _ _ ((row b).mpr hit))
  have last {a : X} (na : ¬ Origin Q a) (hit : Q k a) : ¬ Aligned Q a l := by
    intro al
    have lk := back nl kl
    have same : Same Q l o k :=
      fun t r => ⟨fun h => (ho t h).elim,fun h => (lk t r h).elim⟩
    exact ho a (((cf_four_change g na nl al o k).mp same a (.inl rfl)).mpr hit)
  exact ⟨e,f,k,l,ne,nf,nk,nl,cross,cut,
    cf_four_separate g ne nk (first ef kf),cf_four_separate g ne nl (last ne ke),
    cf_four_separate g nf nk (first (back nf ef) ke),cf_four_separate g nf nl (last nf kf)⟩

/-- The entire additive group on incidence rows is already present
    before ruling out a fixed point. It is independent of the polarity sign. -/
theorem cf_addition (g : cf_seed Q e o M) : SumLaws Q o := by
  have slides := cf_slides g
  have four := cf_four g
  have zero := (cf_empty g).1
  have ho : ∃ v, Origin Q v := ⟨o,zero⟩
  have rev := Generation.intrinsic_reversible ho slides four
  have pin {z : X} (s : SameRow Q o z) : z = o :=
    (cf_classify g _).1.mp (fun k h => zero k ((s k).mpr h))
  have both (x : X) : ∃ y, IntrinsicSum Q x y o ∧ IntrinsicSum Q y x o := by
    obtain ⟨y,v⟩ := rev.onto x o
    obtain ⟨z,w⟩ := rev.total y x
    have eq := pin (four_comm four zero rev.toProbeSum v w)
    exact ⟨y,v,eq ▸ w⟩
  have at_origin {T : X → X → X → Prop} {x y : X} (t : ProbeSum Q T)
      (v : IntrinsicSum Q x y o) : T x y o := by
    obtain ⟨z,w⟩ := t.total x y
    exact pin (Generation.intrinsic_single ho four v ⟨_,t,w⟩) ▸ w
  refine ⟨zero,slides,four,rev,fun s t => Generation.intrinsic_single ho four s t,
    fun a b u v => four_assoc four zero rev.toProbeSum a b u v,
    fun s t => four_comm four zero rev.toProbeSum s t,?_,both,?_,
    fun h g s t => Generation.sum_rows ho four h g s t,?_⟩
  · intro x y z u v l r eq k
    have back (nk : ¬ Origin Q k) : Q y k ↔ Q z k :=
      rev.back nk l r (fun w _ => eq w) k (Or.inl rfl)
    exact ⟨fun h => (back (fun o => o y (g.1 _ _ h))).mp h,
      fun h => (back (fun o => o z (g.1 _ _ h))).mpr h⟩
  · intro x k nk s
    obtain ⟨_,u,_⟩ := both x
    exact four_slide four zero u nk s
  intro x
  obtain ⟨y,u,v⟩ := both x
  exact ⟨y,fun t => ⟨at_origin t u,at_origin t v⟩⟩

theorem cf_pull (g : cf_seed Q e o N) (m : Generation.Parallel Q M) (fix : M o o)
    (xa : M x a) (yb : M y b) (zc : M z c) (s : IntrinsicSum Q a b c) :
    IntrinsicSum Q x y z := by
  obtain ⟨T,h,t⟩ := s
  let R := fun u v w => ∃ j k l, M u j ∧ M v k ∧ M w l ∧ T j k l
  refine ⟨R,⟨?_,?_,?_⟩,a,b,c,xa,yb,zc,t⟩
  · intro u v
    obtain ⟨j,mj⟩ := m.total u
    obtain ⟨k,mk⟩ := m.total v
    obtain ⟨l,out⟩ := h.total j k
    obtain ⟨_,ml⟩ := m.onto l
    exact ⟨_,j,k,l,mj,mk,ml,out⟩
  · intro u hu v
    obtain rfl := (cf_classify g _).1.mp hu
    obtain ⟨j,mj⟩ := m.total v
    exact ⟨⟨_,j,j,fix,mj,mj,(h.zero hu j).1⟩,⟨j,_,j,mj,fix,mj,(h.zero hu j).2⟩⟩
  · rintro k _ _ _ _ _ _ nk dx dy ⟨_,_,_,u,v,w,g⟩ ⟨_,_,_,u',v',w',g'⟩
    exact (m.compare nk w w').mpr
      (h.compatible nk ((m.compare nk u u').mp dx) ((m.compare nk v v').mp dy) g g')

theorem cf_linear (g : cf_seed Q e o M) (d : sc_pair Q U V)
    (xa : U x a) (yb : U y b) (zc : U z c) (s : IntrinsicSum Q x y z) :
    IntrinsicSum Q a b c :=
  cf_pull g (parallel_reverse (cf_pair g d).1) (cf_pair g d).2 xa yb zc s

#print axioms cf_four_change
#print axioms cf_four_separate
#print axioms cf_four_cross
#print axioms cf_four_partner
#print axioms cf_four
#print axioms cf_addition
#print axioms cf_pull
#print axioms cf_linear
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
