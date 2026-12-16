import ReturnArithmeticShift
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

theorem rsl_nf (w : rw_marked Q e o f M D P) : ¬ Origin Q f :=
  fun h => pmx_live w.1 (ra_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)

theorem rsl_orbit (w : rw_marked Q e o f M D P) (nx : ¬ Origin Q x)
    (ny : ¬ Origin Q y) (al : Aligned Q x y) : ∃ U V, sc_pair Q U V ∧ U x y := by
  obtain ⟨a,_,d,xa,ea⟩ := rs_turns w (ra_origin w) x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨_,_,m,u⟩ := rs_active w (ra_origin w) ea (fun z => nx ((d.origin xa).mpr z))
  have ab := (ir_aligned d xa yb).mp al
  have eb := total_aligned_flip ((m.1.2.2 u b).mpr (total_aligned_flip ab))
  obtain ⟨_,_,n,v⟩ := rs_active w (ra_origin w) eb (fun z => ny ((d.origin yb).mpr z))
  exact ⟨_,_,ir_pair d.flip (sc_join (rb_shift_back m) n),a,b,xa,yb,e,u,v⟩

theorem rsl_read (sym : ∀ i j, Q i j → Q j i) (p : sc_pair Q H J)
    (ab : H a b) (s : Same Q a x y) : Same Q b x y := by
  intro t rt
  obtain ⟨k,rk,row⟩ := total_aligned_flip ((p.1.2.2 ab t).mpr (total_aligned_flip (rw_align rt)))
  exact (rw_column sym row).symm.trans ((s k rk).trans (rw_column sym row))

theorem rsl_reverse (w : rw_marked Q e o f M D P) (ny : ¬ Origin Q y) (h : sx_quiet Q x y) :
    sx_quiet Q y x := by
  intro t rt xt
  obtain ⟨_,_,m,yt⟩ := rsl_orbit w ny (fun z => z x (w.1 _ _ xt)) (rw_align rt)
  obtain ⟨b,bx⟩ := m.2.1.2.1 x
  obtain ⟨a,ra,row⟩ := total_aligned_flip (m.2.1.aligned bx)
  exact h a ra (w.1 _ _ ((row y).mpr (((sc_swap w.1 m).2.2 bx yt).mpr xt)))

theorem rsl_perp (w : rw_marked Q e o f M D P) (x : X) :
    ∃ k, ¬ Origin Q k ∧ sx_quiet Q k x := by
  obtain ⟨a,_,d,xa,ea⟩ := rs_turns w (ra_origin w) x
  obtain ⟨k,kf⟩ := d.right f
  exact ⟨k,fun z => rsl_nf w ((d.origin kf).mp z),
    rr_quiet d.flip kf xa ((rs_line w (ra_origin w) a).mpr ea)⟩

theorem rsl_test (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k) (x : X) :
    (∃ t, Radial Q k t ∧ Q x t) ∨ sx_quiet Q k x := by
  obtain ⟨a,_,d,ka,ea⟩ := rs_turns w (ra_origin w) k
  obtain ⟨y,xy⟩ := d.left x
  obtain ⟨H,J,p,ha⟩ := rs_active w (ra_origin w) ea (fun z => nk ((d.origin ka).mpr z))
  rcases pmx_decide w.1 (ra_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · have at' := total_aligned_flip ((p.1.2.2 ha t).mp (total_aligned_flip (rw_align rt)))
    obtain ⟨v,tv⟩ := d.right t
    exact .inl (rw_hit w.1 (rw_line.mpr ((ir_aligned d ka tv).mpr at')) ((d.edge xy tv).mpr yt))
  right
  apply rr_quiet d.flip ka xy
  intro t rt yt
  obtain ⟨u,ru,r⟩ := total_aligned_flip ((p.1.2.2 ha t).mpr (total_aligned_flip (rw_align rt)))
  exact ey u ru ((rw_column w.1 r).mpr yt)

theorem rsl_move (w : rw_marked Q e o f M D P) (x : X) :
    ∃ T, Generation.Parallel Q T ∧ T o x := by
  obtain ⟨_,m,ox⟩ := rs_move w (ra_origin w) x
  exact ⟨_,rs_reflect w (ra_origin w) m,ox⟩

theorem rsl_join (w : rw_marked Q e o f M D P) (x y : X) :
    ∃ k, ¬ Origin Q k ∧ Same Q k x y := by
  obtain ⟨_,m,ox⟩ := rsl_move w x
  obtain ⟨z,zy⟩ := m.onto y
  obtain ⟨k,nk,kz⟩ := rsl_perp w z
  exact ⟨k,nk,(m.compare nk ox zy).mp
    (fun c rc => ⟨fun h => (ra_origin w c h).elim,fun h => (kz c rc h).elim⟩)⟩



theorem rsl_reverse_line (w : rw_marked Q e o f M D P) (x : X) :
    sx_quiet Q e x ↔ Aligned Q f x := by
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  obtain ⟨a,ea⟩ := d.left e
  have na : ¬ Origin Q a := fun z => pmx_live w.1 (ra_step w) ((d.origin ea).mpr z)
  have read (y : X) : sx_quiet Q e y ↔ Aligned Q a y := by
    obtain ⟨b,by'⟩ := d.right y
    apply Iff.trans _ ((rs_line w (ra_origin w) b).trans (ir_aligned d ea by'))
    exact ⟨rr_quiet d.flip fe by',rr_quiet d fe by'⟩
  obtain ⟨_,_,p,af⟩ := rsl_orbit w na (rsl_nf w) ((read f).mp w.2.2.2.1)
  apply (read x).trans
  exact ⟨fun h => total_aligned_flip ((p.1.2.2 af x).mp (total_aligned_flip h)),
    fun h => total_aligned_flip ((p.1.2.2 af x).mpr (total_aligned_flip h))⟩

theorem rsl_detect (w : rw_marked Q e o f M D P)
    (hit : ∃ t, Radial Q e t ∧ Q k t) : Detects Q f k := by
  intro a off b ab
  have fa : sx_quiet Q f a := fun t r => off t (.inl r)
  have ka : sx_quiet Q k a := fun t r => off t (.inr r)
  obtain ⟨_,_,p,ea⟩ := rs_active w (ra_origin w) ((rs_line w (ra_origin w) a).mp fa)
    (fun z => z b ab)
  obtain ⟨t,rt,kt⟩ := hit
  have ak := rsl_reverse w (fun z => z b ab) ka
  have sk := rsl_read w.1 (rb_shift_back p) ea (show Same Q a o k from
    fun t r => ⟨fun h => (ra_origin w t h).elim,fun h => (ak t r h).elim⟩)
  exact ra_origin w t ((sk t rt).mpr kt)

theorem rsl_meet (w : rw_marked Q e o f M D P)
    (nk : ¬ Origin Q k) (hit : ∃ t, Radial Q e t ∧ Q k t) (uf : Q u f) (x : X) :
    ∃ b, Q b f ∧ Same Q k x b := by
  have ho := ra_origin w
  obtain ⟨T,q,ou⟩ := rsl_move w u
  obtain ⟨y,yx⟩ := q.onto x
  have finish {a : X} (fa : sx_quiet Q f a) (ya : Same Q k y a) :
      ∃ b, Q b f ∧ Same Q k x b := by
    obtain ⟨b,ab⟩ := q.total a
    have ub := (q.compare (rsl_nf w) ou ab).mp
      (fun t r => ⟨fun h => (ho t h).elim,fun h => (fa t r h).elim⟩)
    exact ⟨b,(ub f (.inl rfl)).mp uf,(q.compare nk yx ab).mp ya⟩
  rcases rsl_test w nk y with ⟨b,rb,yb⟩|quiet
  · obtain ⟨t,rt,kt⟩ := hit
    obtain ⟨_,_,m,kb⟩ := rsl_orbit w nk (fun h => h _ (w.1 _ _ yb)) (rw_align rb)
    obtain ⟨v,tv⟩ := m.2.1.1 t
    have ev := (m.2.1.2.2 tv e).mp (rw_align rt)
    have vb := w.1 _ _ ((m.2.2 kb tv).mp kt)
    exact finish ((rs_line w ho v).mpr ev)
      (rsl_read w.1 (rb_shift_back m) kb (rb_shift_meet w.1 yb vb))
  exact finish (fun t _ => ho t)
    (fun t r => ⟨fun h => (quiet t r h).elim,fun h => (ho t h).elim⟩)

theorem rsl_fixed (w : rw_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e) (xf : Q x f) (xy : N x y)
    (same : SameRow Q x y) : False := by
  obtain ⟨k,nk,kx⟩ := rsl_perp w x
  have low : Same Q k o x := fun t r =>
    ⟨fun h => (ra_origin w t h).elim,fun h => (kx t r h).elim⟩
  have high := (p.compare nk oe xy).mp low
  have ke : sx_quiet Q k e :=
    fun t r et => kx t r ((same t).mpr ((high t r).mp et))
  have ek := rsl_reverse w (pmx_live w.1 (ra_step w)) ke
  obtain ⟨_,_,h,fk⟩ := rsl_orbit w (rsl_nf w) nk ((rsl_reverse_line w _).mp ek)
  have sk := rsl_read w.1 (rb_shift_back h) fk low
  exact ra_origin w f ((sk f (.inl rfl)).mpr xf)


theorem rsl_slide (w : rw_marked Q e o f M D P)
    (p : Generation.Parallel Q N) (oe : N o e)
    (uv : N u v) (uf : Q u f) (vf : Q v f) : Slide Q f N := by
  have nf := rsl_nf w
  refine ⟨p,?_⟩
  intro x y xy
  obtain ⟨k,nk,s⟩ := rsl_join w x y
  rcases pmx_decide w.1 (ra_step w) w.2.2.2.1 k with hit|quiet
  · obtain ⟨b,bf,r⟩ := rsl_meet w nk hit uf x
    obtain ⟨z,bz⟩ := p.total b
    have low := (p.compare nk xy bz).mp r
    have bk : Same Q k b z := link (flip r) (link s low)
    have zf := (rb_shift_row w.1 p (fun _ => ⟨u,v,uv,uf,vf⟩) bz).mp bf
    have high := rb_shift_meet w.1 bf zf
    obtain ⟨_,move,mb⟩ := rsl_move w b
    have same := detects_row (rsl_detect w hit)
      w.1 (ra_origin w) nf nk move mb high bk
    exact (rsl_fixed w p oe bf bz same).elim
  obtain ⟨_,_,m,fk⟩ := rsl_orbit w nf nk ((rsl_reverse_line w _).mp quiet)
  exact rsl_read w.1 (rb_shift_back m) fk s

theorem rsl_unit (w : rw_marked Q e o f M D P) :
    ∃ N, Slide Q f N ∧ N o e := by
  have ho := ra_origin w
  have nf := rsl_nf w
  have p := rs_reflect w ho w.2.1
  have oe := w.2.2.1
  obtain ⟨a,ae⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
  obtain ⟨x,xa⟩ := w.2.2.2.2.1.right a
  have xf := (w.2.2.2.2.1.edge xa w.2.2.2.2.2.1).mpr ae
  obtain ⟨b,bx⟩ := p.onto x
  have pos : ¬ sx_quiet Q f b := by
    intro q
    have s : Same Q f o b := fun t r => ⟨fun h => (ho t h).elim,fun h => (q t r h).elim⟩
    exact rs_back w ho f (.inl rfl) (((p.compare nf oe bx).mp s f (.inl rfl)).mpr xf)
  obtain ⟨t,r,bt⟩ := (rsl_test w nf b).resolve_right pos
  obtain ⟨V,U,d,ft⟩ := rsl_orbit w nf (fun h => h _ (w.1 _ _ bt)) (rw_align r)
  obtain ⟨z,xz⟩ := d.2.1.1 x
  obtain ⟨y,zy⟩ := p.total z
  have du := sc_swap w.1 d
  have zt := (du.2.2 xz ft).mp xf
  have bz := rsl_read w.1 (rb_shift_back d) ft (rb_shift_meet w.1 bt zt)
  obtain ⟨i,oi⟩ := du.1.1 o
  have hi := (sc_origin du oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate du
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun k => ⟨fun h => (hi k h).elim,fun h => (ho k h).elim⟩)
  have slide := chain_parallel (rs_reflect w ho (rs_pair w ho m)) p
  have ue : Chain N M o e := ⟨o,oo,oe⟩
  have xy : Chain N M x y := ⟨z,sat _ _ _ xz am_refl,zy⟩
  exact ⟨_,rsl_slide w slide ue xy xf (((p.compare nf bx zy).mp bz f (.inl rfl)).mp xf),ue⟩



theorem rsl_axis (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (al : Aligned Q e a) (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := ra_origin w
  rcases ra_axis w al with r|⟨U,V,d,ea⟩
  · exact ⟨_,⟨rs_reflect w ho (rs_same Q),fun h t _ => h t⟩,am_rev r⟩
  have na := fun h => pmx_live w.1 (ra_step w) ((sc_origin d ea).mpr h)
  have ak := rsl_reverse w na (x:=k) (fun t rt h => ho t ((ka t rt).mpr h))
  have ek : sx_quiet Q e k := by
    intro t rt kt
    obtain ⟨v,rv,row⟩ := total_aligned_flip ((d.1.2.2 ea t).mp
      (total_aligned_flip (rw_align rt)))
    exact ak v rv (w.1 _ _ ((row k).mpr (w.1 _ _ kt)))
  obtain ⟨_,_,p,fk⟩ := rsl_orbit w (rsl_nf w) nk ((rsl_reverse_line w k).mp ek)
  obtain ⟨T,s,oe⟩ := rsl_unit w
  have sk : Slide Q k T :=
    ⟨s.toParallel,fun h => rsl_read w.1 p fk (s.along h)⟩
  obtain ⟨i,oi⟩ := d.1.1 o
  have hi := (sc_origin d oi).mp ho
  obtain ⟨N,m,sat⟩ := ge_saturate d
  have oo := sat _ _ _ oi (show SameRow Q i o from
    fun t => ⟨fun h => (hi t h).elim,fun h => (ho t h).elim⟩)
  have q := rs_reflect w ho (rs_pair w ho m)
  exact ⟨_,via_motion (parallel_reverse q) nk sk,o,e,oo,oe,sat _ _ _ ea am_refl⟩

theorem rsl_begin (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (ka : Same Q k o a) : ∃ T, Slide Q k T ∧ T o a := by
  have ho := ra_origin w
  obtain ⟨b,V,d,ab,al⟩ := rs_turns w ho a
  obtain ⟨j,kj⟩ := d.left k
  obtain ⟨t,ot⟩ := d.left o
  have h := (d.origin ot).mp ho
  have same : SameRow Q t o := fun i => ⟨fun u => (h i u).elim,fun u => (ho i u).elim⟩
  have jb : Same Q j o b := fun i r => (same i).symm.trans (d.same kj ot ab ka i r)
  obtain ⟨T,s,ob⟩ := rsl_axis w (fun h => nk ((d.origin kj).mpr h)) al jb
  have sl : Slide Q j (Chain (SameRow Q) T) := by
    refine ⟨chain_parallel (rs_reflect w ho (rs_same Q)) s.toParallel,?_⟩
    rintro _ _ ⟨_,r,t⟩ i ri
    exact (r i).trans (s.along t i ri)
  exact ⟨_,via_slide d kj sl,t,b,ot,⟨o,same,ob⟩,ab⟩

/-- Every comparison class is swept out by slides even when names repeat. -/
theorem ra_slides (w : rw_marked Q e o f M D P) : Generation.Slides Q := by
  intro k nk x y s
  obtain ⟨T,t,ox⟩ := rsl_move w x
  obtain ⟨a,ay⟩ := t.onto y
  obtain ⟨A,sl,oa⟩ := rsl_begin w nk ((t.compare nk ox ay).mpr s)
  exact ⟨_,via_motion (parallel_reverse t) nk sl,o,a,ox,oa,ay⟩

#print axioms rsl_nf
#print axioms rsl_orbit
#print axioms rsl_read
#print axioms rsl_reverse
#print axioms rsl_perp
#print axioms rsl_test
#print axioms rsl_move
#print axioms rsl_join
#print axioms rsl_reverse_line
#print axioms rsl_detect
#print axioms rsl_meet
#print axioms rsl_fixed
#print axioms rsl_slide
#print axioms rsl_unit
#print axioms rsl_axis
#print axioms rsl_begin
#print axioms ra_slides
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
