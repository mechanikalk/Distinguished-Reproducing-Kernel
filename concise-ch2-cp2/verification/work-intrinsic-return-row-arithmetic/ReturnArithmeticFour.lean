import ReturnArithmeticOrigin
import ReturnArithmeticShift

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

/-- Any two live directions on the same line occur in one paired orbit. -/
theorem af_orbit (w : rw_marked Q e o f M D P)
    (na : ¬ Origin Q a) (nb : ¬ Origin Q b) (al : Aligned Q a b) :
    ∃ H J, sc_pair Q H J ∧ H a b := by
  have z := ra_origin w
  obtain ⟨u,V,d,au,eu⟩ := rs_turns w z a
  obtain ⟨v,bv⟩ := d.left b
  obtain ⟨_,_,p,x⟩ := rs_active w z eu (fun h => na ((d.origin au).mpr h))
  have ev := total_aligned_flip ((p.1.2.2 x v).mpr
    (total_aligned_flip ((ir_aligned d au bv).mp al)))
  obtain ⟨_,_,q,y⟩ := rs_active w z ev (fun h => nb ((d.origin bv).mpr h))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back p) q),u,v,au,bv,e,x,y⟩

/-- Reading along a live direction depends only on its line. -/
theorem af_change (w : rw_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (al : Aligned Q a b) (x y : X) : Same Q b x y ↔ Same Q a x y := by
  obtain ⟨_,_,p,ab⟩ := af_orbit w na nb al
  constructor
  · intro s t rt
    obtain ⟨v,rv,tv⟩ := total_aligned_flip
      ((p.1.2.2 ab t).mp (total_aligned_flip (rw_align rt)))
    exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))
  intro s t rt
  obtain ⟨v,rv,tv⟩ := total_aligned_flip
    ((p.1.2.2 ab t).mpr (total_aligned_flip (rw_align rt)))
  exact (rw_column w.1 tv).symm.trans ((s v rv).trans (rw_column w.1 tv))

theorem af_back (w : rw_marked Q e o f M D P) (nb : ¬ Origin Q b)
    (ab : sx_quiet Q a b) : sx_quiet Q b a := by
  intro t rt at'
  obtain ⟨_,_,p,bt⟩ := af_orbit w nb (fun h => h a (w.1 _ _ at')) (rw_align rt)
  obtain ⟨u,ua⟩ := p.2.1.2.1 a
  obtain ⟨v,rv,row⟩ := total_aligned_flip (p.2.1.aligned ua)
  exact ab v rv (w.1 _ _ ((row b).mpr (((sc_swap w.1 p).2.2 ua bt).mpr at')))

/-- Pull the common quiet row to the reference axis, then pull its
    two quiet directions back along the transverse turn. Both pulled
    directions are now on the reference axis itself. -/
theorem af_shorten (w : rw_marked Q e o f M D P) (na : ¬ Origin Q a)
    (nu : ¬ Origin Q u) (ua : sx_quiet Q u a) (ub : sx_quiet Q u b) :
    Aligned Q a b := by
  have z := ra_origin w
  have ne := pmx_live w.1 (ra_step w)
  obtain ⟨k,V,d,uk,ek⟩ := rs_turns w z u
  have nk : ¬ Origin Q k := fun h => nu ((d.origin uk).mpr h)
  have turn := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have shift {x y i} (xy : V x y) (iy : D i y) (ux : sx_quiet Q u x) :
      Aligned Q e i := by
    have ky := rr_quiet d uk xy ux
    have s : Same Q k o y :=
      fun t rt => ⟨fun h => (z t h).elim,fun h => (ky t rt h).elim⟩
    have ey : sx_quiet Q e y :=
      fun t rt h => z t (((af_change w ne nk ek o y).mp s t rt).mpr h)
    exact (rs_line w z i).mp (rr_quiet turn.flip fe iy ey)
  obtain ⟨x,ax⟩ := d.left a
  obtain ⟨y,by'⟩ := d.left b
  obtain ⟨i,ix⟩ := turn.right x
  obtain ⟨j,jy⟩ := turn.right y
  obtain ⟨_,_,p,ei⟩ := rs_active w z (shift ax ix ua)
    (fun h => na ((d.origin ax).mpr ((turn.origin ix).mp h)))
  have ij := total_aligned_flip ((p.1.2.2 ei j).mp (total_aligned_flip (shift by' jy ub)))
  exact (ir_aligned d ax by').mpr ((ir_aligned turn ix jy).mp ij)

theorem af_separate (w : rw_marked Q e o f M D P) (na : ¬ Origin Q a) (nb : ¬ Origin Q b)
    (off : ¬ Aligned Q a b) : Generation.Separates Q a b := by
  have z := ra_origin w
  have detect : Detects Q a b := by
    intro u low t ut
    have nu : ¬ Origin Q u := fun h => h t ut
    have au : sx_quiet Q a u := fun v r => low v (.inl r)
    have bu : sx_quiet Q b u := fun v r => low v (.inr r)
    exact off (af_shorten w na nu (af_back w nu au) (af_back w nu bu))
  intro u v h k
  obtain ⟨_,p,ou⟩ := rs_move w z u
  exact detects_row detect w.1 z na nb (rs_reflect w z p) ou h k

/-- A mate of the motion e ↦ b carries a known contact of e to an
    axis representative of the projection of any row touching b. -/
theorem af_foot (w : rw_marked Q e o f M D P) (x : X) :
    ∃ v, Same Q f o v ∧ Same Q e x v := by
  have z := ra_origin w
  have step := ra_step w
  have q := w.2.2.2.1
  have ne := pmx_live w.1 step
  have hit := (pmx_decide w.1 step q e).resolve_right (fun quiet =>
    z e (((pmx_contact w.1 step q).2 _ _ step.2.1).mpr quiet))
  rcases pmx_decide w.1 step q x with ⟨b,rb,xb⟩|quiet
  · have nb : ¬ Origin Q b := fun h => h x (w.1 _ _ xb)
    obtain ⟨_,_,p,eb⟩ := rs_active w z (rw_align rb) nb
    obtain ⟨t,rt,et⟩ := hit
    obtain ⟨v,tv⟩ := p.2.1.1 t
    have fv := (rs_line w z v).mpr ((p.2.1.2.2 tv e).mp (rw_align rt))
    have vb := w.1 _ _ ((p.2.2 eb tv).mp et)
    exact ⟨v,fun r rr => ⟨fun h => (z r h).elim,fun h => (fv r rr h).elim⟩,
      (af_change w ne nb (rw_align rb) x v).mp (rb_shift_meet w.1 xb vb)⟩
  exact ⟨o,fun _ _ => Iff.rfl,
    fun r rr => ⟨fun h => (quiet r rr h).elim,fun h => (z r h).elim⟩⟩

theorem af_live (w : rw_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem af_cross (w : rw_marked Q e o f M D P) : Generation.Crossing Q e f := by
  intro x y
  have z := ra_origin w
  obtain ⟨_,m,oy⟩ := rs_move w z y
  have p := rs_reflect w z m
  obtain ⟨u,ux⟩ := p.onto x
  obtain ⟨a,fa,ua⟩ := af_foot w u
  obtain ⟨v,av⟩ := p.total a
  exact ⟨v,(p.compare (pmx_live w.1 (ra_step w)) ux av).mp ua,
    flip ((p.compare (af_live w) oy av).mp fa)⟩

theorem af_partner (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k) :
    ∃ l, ¬ Origin Q l ∧ Generation.Crossing Q k l ∧ sx_quiet Q k l := by
  have z := ra_origin w
  have ne := pmx_live w.1 (ra_step w)
  obtain ⟨a,V,d,ka,ea⟩ := rs_turns w z k
  have na : ¬ Origin Q a := fun h => nk ((d.origin ka).mpr h)
  obtain ⟨l,lf⟩ := d.right f
  refine ⟨l,fun h => af_live w ((d.origin lf).mp h),?_,?_⟩
  · intro x y
    obtain ⟨u,xu⟩ := d.left x
    obtain ⟨v,yv⟩ := d.left y
    obtain ⟨j,uj,jv⟩ := af_cross w u v
    obtain ⟨i,ij⟩ := d.right j
    exact ⟨i,d.flip.same ka xu ij ((af_change w ne na ea _ _).mpr uj),
      d.flip.same lf ij yv jv⟩
  have ez : Same Q e o f :=
    fun t rt => ⟨fun h => (z t h).elim,fun h => (w.2.2.2.1 t rt h).elim⟩
  have az := (af_change w ne na ea o f).mpr ez
  exact rr_quiet d.flip ka lf (fun t r h => z t ((az t r).mpr h))

/-- Two occupied projections supply an oblique direction. Its transverse
    partner gives the second crossing and all four separation tests. -/
theorem ra_four (w : rw_marked Q e o f M D P) : Generation.Four Q := by
  have z := ra_origin w
  have ne := pmx_live w.1 (ra_step w)
  have nf := af_live w
  have ef := w.2.2.2.1
  have turn := w.2.2.2.2.1
  have cross := af_cross w
  obtain ⟨x,xe⟩ := (pmx_contact w.1 (ra_step w) ef).1
  obtain ⟨y,yx⟩ := turn.right x
  have yf := (turn.edge yx w.2.2.2.2.2.1).mpr xe
  obtain ⟨k,xk,ky⟩ := cross x y
  have ke := (xk e (.inl rfl)).mp xe
  have kf := (ky f (.inl rfl)).mpr yf
  have nk : ¬ Origin Q k := fun h => h e ke
  obtain ⟨l,nl,cut,kl⟩ := af_partner w nk
  have first {a b : X} (q : sx_quiet Q a b) (hit : Q k b) : ¬ Aligned Q a k := by
    rintro ⟨t,r,row⟩
    exact q t r (w.1 _ _ ((row b).mpr hit))
  have last {a : X} (na : ¬ Origin Q a) (hit : Q k a) : ¬ Aligned Q a l := by
    intro al
    have lk := af_back w nl kl
    have same : Same Q l o k :=
      fun t r => ⟨fun h => (z t h).elim,fun h => (lk t r h).elim⟩
    exact z a (((af_change w na nl al o k).mp same a (.inl rfl)).mpr hit)
  exact ⟨e,f,k,l,ne,nf,nk,nl,cross,cut,
    af_separate w ne nk (first ef kf),af_separate w ne nl (last ne ke),
    af_separate w nf nk (first (af_back w nf ef) ke),af_separate w nf nl (last nf kf)⟩

#print axioms af_orbit
#print axioms af_change
#print axioms af_back
#print axioms af_shorten
#print axioms af_separate
#print axioms af_foot
#print axioms af_live
#print axioms af_cross
#print axioms af_partner
#print axioms ra_four
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
