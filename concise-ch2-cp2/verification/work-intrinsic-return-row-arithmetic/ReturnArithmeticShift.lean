import ReturnRowRead
import ReturnRowLiteral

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

theorem rs_step (w : rw_marked Q e o f M D P) : pmx_step Q e o M := by
  obtain ⟨_,m,oe,_,_,_,s,_⟩ := w
  exact ⟨m,oe,fun x y h => (s x y h).elim Or.inr (fun v => .inl v.1)⟩

theorem rs_active (w : rw_marked Q e o f M D P) (z : Origin Q o) (ax : Aligned Q e a)
    (na : ¬ Origin Q a) : ∃ H J, sc_pair Q H J ∧ H e a := by
  rcases rw_axes w.2.2.2.2.2.2.2 ax with r|⟨H,J,p,ea⟩
  · exact (na (fun k hk => z k ((r k).mpr hk))).elim
  exact ⟨H,J,rw_reflection ⟨o,f,M,D,P,w⟩ H J p,ea⟩

theorem rs_back (w : rw_marked Q e o f M D P) (z : Origin Q o) : sx_quiet Q f e := by
  have sym := w.1
  have quiet := w.2.2.2.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  intro t rt et
  obtain ⟨a,ta,_,ra⟩ := d.ray fe rt
  obtain ⟨b,eb⟩ := d.left e
  obtain ⟨_,_,m,ea⟩ := rs_active w z (rw_align ra)
    (fun za => za b ((d.edge ta eb).mp (sym _ _ et)))
  have u := ir_pair d.flip m
  have ft : ir_push (fun x y => D y x) _ f t := ⟨e,a,fe,ta,ea⟩
  obtain ⟨v,ve⟩ := u.2.1.2.1 e
  obtain ⟨r,rr,row⟩ := total_aligned_flip (u.2.1.aligned ve)
  exact quiet _ rr (sym _ _ ((row f).mpr (((sc_swap sym u).2.2 ve ft).mpr et)))

theorem rs_line (w : rw_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    sx_quiet Q f x ↔ Aligned Q e x := by
  have step := rs_step w
  have back := rs_back w z
  have act {a : X} (al : Aligned Q e a) (na : ¬ Origin Q a) := rs_active w z al na
  obtain ⟨sym,m,oe,q,d,fe,s,g⟩ := w
  have nf : ¬ Origin Q f := fun h => pmx_live sym step ((d.origin fe).mp h)
  have contact := (pmx_contact sym step q).2
  have silent {i j} (ij : M i j) (fi : sx_quiet Q f i) : sx_quiet Q f j := by
    have sm := m.2.2 nf ij oe (fun w rw =>
      ⟨fun u => (fi w rw u).elim,fun u => (z w u).elim⟩)
    exact fun w rw h => back w rw ((sm w rw).mp h)
  have pin {i j} (ij : M i j) (ie : Q i e) (fj : sx_quiet Q f j) :=
    ((s _ _ ij).resolve_left (fun ⟨t,rt,jt⟩ => (contact _ _ ij).mp ie t rt jt)).2.resolve_right
      (fun ⟨t,_,_,rt,jt,_⟩ => fj t rt jt)
  constructor
  · intro fx
    rcases pmx_decide sym step q x with ⟨t,rt,xt⟩|ex
    · obtain ⟨_,_,p,et⟩ := act (rw_align rt) (fun h => h x (sym _ _ xt))
      obtain ⟨b,bx⟩ := p.2.1.2.1 x
      have be := sym _ _ ((p.2.2 et bx).mpr (sym _ _ xt))
      have fb := oc_quiet sym (rb_shift_back (sc_swap sym p)) bx fx
      obtain ⟨v,bv⟩ := m.1 b
      exact (p.2.1.2.2 bx e).mp (pin bv be (silent bv fb))
    obtain ⟨i,ix⟩ := m.2.1 x
    obtain ⟨j,jo⟩ := m.2.1 o
    have ie := (contact _ _ ix).mpr ex
    have je := (contact _ _ jo).mpr (fun t _ => z t)
    have ij := rw_touch g (pin ix ie fx) (pin jo je (fun t _ => z t)) ie je
    exact ⟨o,zero_axis z,fun t => (pmx_row sym m ix jo ij t).symm⟩
  intro ex
  rcases rw_axes g ex with r|⟨_,_,p,ex'⟩
  · exact fun t _ h => z t ((r t).mpr h)
  exact oc_quiet sym (rw_motion_reflect sym (rw_axes g)
    (ge_off sym nf q) p) ex' back


theorem rs_turns (w : rw_marked Q e o f M D P) (z : Origin Q o) (x : X) :
    ∃ b V, Bridge Q Q V ∧ V x b ∧ Aligned Q e b := by
  have sym := w.1
  have d := w.2.2.2.2.1
  have fe := w.2.2.2.2.2.1
  have ident : Bridge Q Q Eq := ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,
    by rintro _ _ _ _ rfl rfl; exact Iff.rfl⟩
  have src (y : X) (ye : Q y e) :
      ∃ a V, Bridge Q Q V ∧ V y a ∧ ∃ H J, sc_pair Q H J ∧ H e a := by
    obtain ⟨u,yu⟩ := w.2.1.1 y
    have silent := ((pmx_contact sym (rs_step w) w.2.2.2.1).2 _ _ yu).mp ye
    rcases ((w.2.2.2.2.2.2.1 _ _ yu).resolve_left
      (fun ⟨t,rt,ut⟩ => silent _ rt ut)).2 with al|⟨_,a,V,_,_,v,ya,ea⟩
    · exact ⟨y,_,ident,rfl,rs_active w z al (fun h => h e ye)⟩
    exact ⟨a,V,v,ya,rs_active w z ea (fun h => (v.origin ya).mpr h e ye)⟩
  obtain ⟨y,xy⟩ := d.left x
  rcases pmx_decide sym (rs_step w) w.2.2.2.1 y with ⟨t,rt,yt⟩|ey
  · obtain ⟨_,_,p,et⟩ := rs_active w z (rw_align rt) (fun h => h y (sym _ _ yt))
    obtain ⟨b,V,v,yb,eb⟩ := lc_touch sym src p et yt
    exact ⟨b,_,rr_compose d v,⟨y,xy,yb⟩,eb⟩
  exact ⟨x,_,ident,rfl,(rs_line w z x).mp (rr_quiet d.flip fe xy ey)⟩

theorem rs_same (Q : X → X → Prop) : pmx_map Q (SameRow Q) :=
  ⟨fun x => ⟨x,fun _ => Iff.rfl⟩,fun x => ⟨x,fun _ => Iff.rfl⟩,
    fun _ xu yv s t r => (xu t).symm.trans ((s t r).trans (yv t))⟩

theorem rs_pair (w : rw_marked Q e o f M D P) (z : Origin Q o) (p : sc_pair Q H J) :
    pmx_map Q H := by
  have s := sx_graph w.1 z (pmx_live w.1 (rs_step w))
  exact pmx_of (parallel_under s.reverse (sc_link w.1 s p).parallel)

theorem rs_move (w : rw_marked Q e o f M D P) (z : Origin Q o)
    (x : X) : ∃ H, pmx_map Q H ∧ H o x := by
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w z x
  rcases rw_axes w.2.2.2.2.2.2.2 ea with r|⟨H,J,p,pa⟩
  · have zx := (d.origin xa).mpr (fun k h => z k ((r k).mpr h))
    exact ⟨_,rs_same Q,fun k => ⟨fun h => (z k h).elim,fun h => (zx k h).elim⟩⟩
  have h := rs_pair w z (rw_reflection ⟨o,f,M,D,P,w⟩ H J p)
  obtain ⟨u,ou⟩ := d.left o
  have zu := (d.origin ou).mp z
  have uo : SameRow Q u o := fun k => ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩
  exact ⟨_,pmx_push d.flip (pmx_join (rs_same Q) (pmx_join w.2.1 h)),u,a,ou,xa,
    o,uo,e,w.2.2.1,pa⟩


theorem rs_aligned (w : rw_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf : ¬ Origin Q f := fun h => pmx_live w.1 (rs_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m.2.2 nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases rw_axes w.2.2.2.2.2.2.2 ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

/-- A changed row cannot share a positive comparison with any
fixed row. No reflection is used here. -/
theorem rs_spread (w : rw_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := rs_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m.2.2 nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

/-- Fixing two marks suffices for a forward displacement to fix
every row. -/
theorem rs_rigid (w : rw_marked Q e o f M D P) (z : Origin Q o) (m : pmx_map Q N) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases rs_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases rw_axes w.2.2.2.2.2.2.2 ex with r|⟨_,_,p,px⟩
  · exact fun k => (r k).symm.trans (pmx_row w.1 m oo xy r k)
  apply False.elim
  apply rw_outside w
  intro a
  obtain ⟨b,ab⟩ := m.1 a
  rcases rs_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩



theorem rs_normal (w : rw_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    ∃ H, pmx_map Q H ∧ ∀ x y, Chain H N x y → SameRow Q x y := by
  obtain ⟨a,ao⟩ := p.2.1 o
  obtain ⟨T,t,oa⟩ := rs_move w z a
  have n := pmx_join t p
  have oo : Chain T N o o := ⟨a,oa,ao⟩
  obtain ⟨b,be⟩ := n.2.1 e
  have eb := total_aligned_flip (rs_aligned w z n oo be)
  rcases rw_axes w.2.2.2.2.2.2.2 eb with r|⟨H,J,h,hb⟩
  · have row := pmx_row w.1 n oo be r
    exact False.elim (pmx_live w.1 (rs_step w) fun v ev => z v ((row v).mpr ev))
  have pair := rw_reflection ⟨o,f,M,D,P,w⟩ H J h
  obtain ⟨u,ou⟩ := pair.1.1 o
  have zu := (sc_origin pair ou).mp z
  obtain ⟨G,g,sat⟩ := ge_saturate pair
  have l := rs_pair w z g
  have hold : G o o := sat _ _ _ ou (fun k =>
    ⟨fun h => (zu k h).elim,fun h => (z k h).elim⟩)
  have gb : G e b := sat _ _ _ hb (fun _ => Iff.rfl)
  refine ⟨_,pmx_join l t,?_⟩
  rintro x y ⟨c,⟨i,xi,ic⟩,cy⟩
  exact rs_rigid w z (pmx_join l n) ⟨o,hold,oo⟩ ⟨b,gb,be⟩ ⟨i,xi,c,ic,cy⟩

theorem rs_reflect (w : rw_marked Q e o f M D P) (z : Origin Q o) (p : pmx_map Q N) :
    Generation.Parallel Q N := by
  obtain ⟨H,h,fix⟩ := rs_normal w z p
  refine ⟨p.1,p.2.1,?_⟩
  intro k x y u v nk xu yv
  refine ⟨p.2.2 nk xu yv,?_⟩
  intro same
  obtain ⟨a,ax⟩ := h.2.1 x
  obtain ⟨b,by'⟩ := h.2.1 y
  have au := fix a u ⟨x,ax,xu⟩
  have bv := fix b v ⟨y,by',yv⟩
  exact h.2.2 nk ax by' (fun t rt => (au t).trans ((same t rt).trans (bv t).symm))

theorem rs_axis (w : rw_marked Q e o f M D P) (z : Origin Q o) (xu : M x u) :
    Aligned Q e x ↔ Aligned Q e u := by
  have nf : ¬ Origin Q f := fun h => pmx_live w.1 (rs_step w) ((w.2.2.2.2.1.origin w.2.2.2.2.2.1).mp h)
  have cmp := (rs_reflect w z w.2.1).compare nf xu w.2.2.1
  have back := rs_back w z
  apply (rs_line w z _).symm.trans
  apply Iff.trans _ (rs_line w z _)
  constructor
  · intro fx k rk uk
    exact back k rk ((cmp.mp (fun t rt =>
      ⟨fun h => (fx t rt h).elim,fun h => (z t h).elim⟩) k rk).mp uk)
  intro fu k rk xk
  exact z k ((cmp.mpr (fun t rt =>
    ⟨fun h => (fu t rt h).elim,fun h => (back t rt h).elim⟩) k rk).mp xk)

theorem rs_agree (w : rw_marked Q e o f M D P) (z : Origin Q o) (xu : M x u) (yv : M y v) :
    SameRow Q x y ↔ SameRow Q u v :=
  ⟨pmx_row w.1 w.2.1 xu yv,
    pmx_row w.1 (pmx_of (parallel_reverse (rs_reflect w z w.2.1))) xu yv⟩

#print axioms rs_step
#print axioms rs_active
#print axioms rs_back
#print axioms rs_line
#print axioms rs_turns
#print axioms rs_same
#print axioms rs_pair
#print axioms rs_move
#print axioms rs_aligned
#print axioms rs_spread
#print axioms rs_rigid
#print axioms rs_normal
#print axioms rs_reflect
#print axioms rs_axis
#print axioms rs_agree

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
