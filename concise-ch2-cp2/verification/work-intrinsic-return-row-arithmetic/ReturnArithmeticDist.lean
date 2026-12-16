import ReturnArithmeticGroup
import ReturnArithmeticProduct
import ReturnArithmeticFour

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

/-- The forward reading law already implies alignment for any map fixing
    zero, even when surjectivity is unavailable. -/
theorem ad_aligned (w : rw_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v)
    (oo : N o o) (xy : N x y) : Aligned Q x y := by
  have nf := af_live w
  obtain ⟨a,V,d,xa,ea⟩ := rs_turns w z x
  obtain ⟨b,yb⟩ := d.left y
  obtain ⟨k,kf⟩ := d.right f
  have nk : ¬ Origin Q k := fun zh => nf ((d.origin kf).mp zh)
  have kx := rr_quiet d.flip kf xa ((rs_line w z _).mpr ea)
  have ky : sx_quiet Q k y := by
    have se := m nk xy oo (fun t rt =>
      ⟨fun u => (kx t rt u).elim,fun u => (z t u).elim⟩)
    exact fun t rt yt => z t ((se t rt).mp yt)
  have eb := (rs_line w z _).mp (rr_quiet d kf yb ky)
  apply (ir_aligned d xa yb).mpr
  rcases rw_axes w.2.2.2.2.2.2.2 ea with r|⟨_,_,p,pa⟩
  · exact total_aligned_flip ⟨o,zero_axis z,r⟩
  exact total_aligned_flip ((p.1.2.2 pa b).mp (total_aligned_flip eb))

/-- A changed row cannot share a positive comparison with any
fixed row. No reflection is used here. -/
theorem ad_spread (w : rw_marked Q e o f M D P) (z : Origin Q o) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (xy : N x y) :
    SameRow Q x y ∨ ∀ a b, N a b → SameRow Q a b → Radial Q a x := by
  obtain ⟨u,r,row⟩ := ad_aligned w z m oo xy
  rcases r with eq|miss
  · subst u
    exact .inl row
  right
  intro a b ab fixed
  right
  rintro ⟨t,ha,xt⟩
  have nt : ¬ Origin Q t := fun h => h x (w.1 _ _ xt)
  have sm := m nt ab xy (rb_shift_meet w.1 ha xt)
  exact miss ⟨t,xt,(row t).mpr ((sm t (.inl rfl)).mp ((fixed t).mp ha))⟩

/-- Fixing two marks suffices for a forward displacement to fix
every row. -/
theorem ad_rigid (w : rw_marked Q e o f M D P) (z : Origin Q o)
    (total : ∀ a, ∃ b, N a b) (m :
    ∀ {k x y u v}, ¬ Origin Q k → N x u → N y v → Same Q k x y → Same Q k u v) (oo : N o o)
    (ee : N e e) (xy : N x y) : SameRow Q x y := by
  rcases ad_spread w z m oo xy with row|off
  · exact row
  have ex : Aligned Q e x := ⟨x,off _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩
  rcases rw_axes w.2.2.2.2.2.2.2 ex with r|⟨_,_,p,px⟩
  · intro k
    have test (nk : ¬ Origin Q k) := m nk oo xy (fun t _ => r t) k (.inl rfl)
    exact (r k).symm.trans ⟨fun h => (test (fun u => u o (w.1 _ _ h))).mp h,
      fun h => (test (fun u => u y (w.1 _ _ h))).mpr h⟩
  apply False.elim
  apply rw_outside w
  intro a
  obtain ⟨b,ab⟩ := total a
  rcases ad_spread w z m oo ab with fixed|sep
  · exact total_aligned_flip ((p.1.2.2 px a).mpr
      ⟨x,off _ _ ab fixed,fun _ => Iff.rfl⟩)
  exact ⟨a,sep _ _ ee (fun _ => Iff.rfl),fun _ => Iff.rfl⟩

/-- Recover agreement of the missing summands from agreement of the
    other two columns, using only reversal with a fixed first summand. -/
theorem ad_back (g : ag_laws Q o) (nk : ¬ Origin Q k)
    (xu : IntrinsicSum Q x u a) (yv : IntrinsicSum Q y v b)
    (xy : Same Q k x y) (ab : Same Q k a b) : Same Q k u v := by
  obtain ⟨c,yu⟩ := g.reversible.total y u
  have ac := g.reversible.compatible nk xy (fun _ _ => Iff.rfl) xu yu
  exact g.reversible.back nk yu yv (fun i ri => (ac i ri).symm.trans (ab i ri))

/-- Any two total forward maps fixing zero agree on every row
    once they agree at the reference mark. Apply rigidity to the identity
    plus their difference. Neither map has to be onto. -/
theorem ad_agree (w : rw_marked Q e o f M D P) (g : ag_laws Q o)
    (ta : ∀ x, ∃ y, A x y) (tb : ∀ x, ∃ y, B x y)
    (fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v)
    (fb : ∀ {k x y u v}, ¬ Origin Q k → B x u → B y v → Same Q k x y → Same Q k u v)
    (ao : A o o) (bo : B o o) (ea : A e a) (eb : B e a)
    (xu : A x u) (xv : B x v) : SameRow Q u v := by
  let R := fun p q => ∃ i j r, A p i ∧ B p j ∧ IntrinsicSum Q i r j ∧ IntrinsicSum Q p r q
  have total (p : X) : ∃ q, R p q := by
    obtain ⟨i,pi⟩ := ta p
    obtain ⟨j,pj⟩ := tb p
    obtain ⟨r,ir⟩ := g.reversible.onto i j
    obtain ⟨q,pr⟩ := g.reversible.total p r
    exact ⟨q,i,j,r,pi,pj,ir,pr⟩
  have pass : ∀ {k x y u v}, ¬ Origin Q k → R x u → R y v → Same Q k x y → Same Q k u v := by
    rintro k p q s t nk ⟨i,j,r,pi,pj,ir,pr⟩ ⟨l,m,h,ql,qm,lh,qh⟩ pq
    exact g.reversible.compatible nk pq (ad_back g nk ir lh (fa nk pi ql pq) (fb nk pj qm pq)) pr qh
  have zz (p : X) := (g.reversible.zero g.origin p).2
  obtain ⟨r,ur⟩ := g.reversible.onto u v
  obtain ⟨t,xr⟩ := g.reversible.total x r
  have xt := ad_rigid w g.origin total pass ⟨o,o,o,ao,bo,zz o,zz o⟩
    ⟨a,a,o,ea,eb,zz a,zz e⟩ (show R x t from ⟨u,v,r,xu,xv,ur,xr⟩)
  have eq := g.cancel (zz x) xr xt
  exact g.single ((ag_rows w am_refl eq am_refl).mp (zz u)) ur

theorem ad_axis (w : rw_marked Q e o f M D P) (m : am_mul Q e o a x u) :
    Aligned Q e a := by
  rcases m with ⟨ao,_⟩|⟨_,_,p,ea,_⟩
  · exact am_along (am_null w) (am_rev ao)
  exact p.1.aligned ea

theorem ad_compare (w : rw_marked Q e o f M D P) (nk : ¬ Origin Q k)
    (m : am_mul Q e o a x u) (n : am_mul Q e o a y v) (xy : Same Q k x y) :
    Same Q k u v := by
  rcases m with ⟨ao,uo⟩|⟨_,_,p,ea,xu⟩
  · have vo := (am_zero w n).mpr (.inl ao)
    exact fun t _ => (uo t).trans (vo t).symm
  have h := am_exact w p
  obtain ⟨z,yz⟩ := h.1.1 y
  have zv := am_congr w (am_of h ea yz) n am_refl am_refl
  have uz := (rs_pair w (ra_origin w) h).2.2 nk xu yz xy
  exact fun t rt => (uz t rt).trans (zv t)

/-- The pointwise sum of the two actions and the action of their sum
    preserve all parallel readings and agree at zero and the unit. The
    right argument ranges over the entire space. -/
theorem ad_right (w : rw_marked Q e o f M D P) (g : ag_laws Q o)
    (s : IntrinsicSum Q a b c) (ha : am_mul Q e o a x u) (hb : am_mul Q e o b x v)
    (hc : am_mul Q e o c x t) : IntrinsicSum Q u v t := by
  have aa := ad_axis w ha
  have ab := ad_axis w hb
  have ac := ad_axis w hc
  let A := fun p q => ∃ i j, am_mul Q e o a p i ∧ am_mul Q e o b p j ∧ IntrinsicSum Q i j q
  have ta (p : X) : ∃ q, A p q := by
    obtain ⟨i,ai,_⟩ := am_total w aa p
    obtain ⟨j,bj,_⟩ := am_total w ab p
    obtain ⟨q,ij⟩ := g.reversible.total i j
    exact ⟨q,i,j,ai,bj,ij⟩
  have tb (p : X) : ∃ q, am_mul Q e o c p q := by
    obtain ⟨q,m,_⟩ := am_total w ac p
    exact ⟨q,m⟩
  have fa : ∀ {k x y u v}, ¬ Origin Q k → A x u → A y v → Same Q k x y → Same Q k u v := by
    rintro k p q i j nk ⟨d,h,ad,bh,dh⟩ ⟨l,m,al,bm,lm⟩ pq
    exact g.reversible.compatible nk (ad_compare w nk ad al pq) (ad_compare w nk bh bm pq) dh lm
  obtain ⟨z,uv⟩ := g.reversible.total u v
  have zt := ad_agree w g ta tb fa (fun nk => ad_compare w nk)
    ⟨o,o,am_zero_right w aa,am_zero_right w ab,(g.reversible.zero g.origin o).1⟩
    (am_zero_right w ac) ⟨a,b,am_one_right w aa,am_one_right w ab,s⟩
    (am_one_right w ac) (show A x z from ⟨u,v,ha,hb,uv⟩) hc
  exact (ag_rows w am_refl am_refl zt).mp uv

/-- Scalar evaluation is equivalently evaluation of a total motion
    preserving parallel readings forward and fixing the origin. This
    includes zero and requires neither surjectivity nor a mate. -/
theorem ad_iff (w : rw_marked Q e o f M D P) (g : ag_laws Q o) :
    am_mul Q e o a x u ↔ ∃ N : X → X → Prop, (∀ y, ∃ v, N y v) ∧
      (∀ {k y z v t}, ¬ Origin Q k → N y v → N z t → Same Q k y z → Same Q k v t) ∧
      N o o ∧ N e a ∧ N x u := by
  have all (al : Aligned Q e a) (p : X) : ∃ q, am_mul Q e o a p q := by
    obtain ⟨q,m,_⟩ := am_total w al p
    exact ⟨q,m⟩
  constructor
  · intro m
    have al := ad_axis w m
    exact ⟨_,all al,fun nk => ad_compare w nk,am_zero_right w al,am_one_right w al,m⟩
  rintro ⟨N,total,pass,oo,ea,xu⟩
  have al := ad_aligned w g.origin pass oo ea
  obtain ⟨v,xv⟩ := all al x
  have vu := ad_agree w g (all al) total (fun nk => ad_compare w nk) pass
    (am_zero_right w al) oo (am_one_right w al) ea xv xu
  exact am_move w xv am_refl am_refl vu

#print axioms ad_aligned
#print axioms ad_spread
#print axioms ad_rigid
#print axioms ad_back
#print axioms ad_agree
#print axioms ad_axis
#print axioms ad_compare
#print axioms ad_right
#print axioms ad_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
