import RHMotion

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {H N : X → X → Prop}

/-- Forward reachability from the origin. Neither sums nor inverses occur
    in these instructions. -/
def Walk (M H : X → X → Prop) (o x : X) : Prop :=
  ∀ S : X → Prop, S o → (∀ a b, S a → M a b → S b) →
    (∀ a b, S a → H a b → S b) → S x

theorem frame_translation (w : rw_marked Q e o f M D P) (en : IntrinsicSum Q e n o)
    (p : pmx_map Q N) (oe : N o e) (no : N n o) (xy : N x y) :
    IntrinsicSum Q x e y := by
  have g := (an_group w).reversible
  have zero := g.toProbeSum.zero (ra_origin w)
  have tr : pmx_map Q (IntrinsicSum Q n) :=
    ⟨g.toProbeSum.total n,g.onto n,fun nk xu yv comp =>
      g.toProbeSum.compatible nk (fun _ _ => Iff.rfl) comp xu yv⟩
  obtain ⟨z,xz⟩ := g.toProbeSum.total x e
  have zy := rs_rigid w (ra_origin w) (pmx_join tr p)
    ⟨n,(zero n).2,no⟩ ⟨o,an_swap w en,oe⟩ ⟨x,an_swap w (ro_back w xz en),xy⟩
  exact (ag_rows w am_refl am_refl zy).mp xz

/-- The incoming contact decides which of two affine laws holds everywhere. -/
theorem frame_cases (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) :
    (∀ {x y}, M x y → IntrinsicSum Q x e y) ∨
    (∀ {x y}, M x y → IntrinsicSum Q x y e) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨k,ko⟩ := w.2.1.2.1 o
  have incoming := (rt_incoming w (ra_origin w) ko).2.2
  rcases an_contact w en with ee|ne
  · have ke : k = e := pin (.inl rfl) (incoming e am_unit ee)
    subst k
    obtain ⟨i,_,pair,_,ii,_⟩ := an_quarter w en
    have ri := ad_axis w ii
    have rot := rs_pair w (ra_origin w) pair
    have sq {a b : X} (ab : IntrinsicSum Q a b o) :
        Chain (am_mul Q e o i) (am_mul Q e o i) a b := by
      obtain ⟨u,au,_⟩ := am_total w ri a
      obtain ⟨v,uv,_⟩ := am_total w ri u
      exact ⟨u,au,am_move w uv am_refl am_refl (an_unique w (an_twice w en ii au uv) ab)⟩
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    right
    intro x y xy
    obtain ⟨z,xz,zx⟩ := (an_group w).inverse x
    have zy := frame_translation w en (pmx_join (pmx_join rot rot) w.2.1)
      ⟨o,sq (zero o).1,w.2.2.1⟩ ⟨e,sq (an_swap w en),ko⟩ ⟨x,sq zx,xy⟩
    exact az_rotate w xz zy (zero e).1
  have rn := az_diff_axis w am_unit (am_null w) en
  have kn : k = n := pin (rw_exact pin rn) (incoming n rn ne)
  subst k
  exact .inl (fun xy => frame_translation w en w.2.1 w.2.2.1 ko xy)

theorem walk_lattice (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : RootMotion Q e H) (hi : Turn Q e o i) (ei : H e i) :
    Walk M H o z ↔ Gaussian Q e o i z := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨J,_,_,pair,_,_,_⟩ := id h
  have mul {a b : X} (ab : H a b) : am_mul Q e o i a b := .inr ⟨H,J,pair,ei,ab⟩
  constructor
  · intro path
    refine path _ (gaussian_real w hi (.inl (rc_null am_refl))) ?_
      (fun _ _ hx xy => gaussian_rotate w hi hx (mul xy))
    intro x y hx xy
    have he := gaussian_real w hi (.inl (count_one w))
    rcases frame_cases w pin with tr|flip
    · exact gaussian_add w hx he (tr xy)
    obtain ⟨a,xa,_⟩ := g.inverse x
    exact gaussian_add w he (gaussian_neg w hx xa) (ro_back w (an_swap w (flip xy)) xa)
  intro hz S so shift step
  let Good (d : X) := Aligned Q e d ∧
    ∀ x y, Aligned Q e x → S x → IntrinsicSum Q x d y → S y
  have move {a b : X} (rb : Aligned Q e b) (sab : SameRow Q a b) (sa : S a) : S b := by
    have eq : a = b := pin (rw_exact pin rb) sab
    subst a
    exact sa
  have go : Good o := by
    refine ⟨am_null w,?_⟩
    intro x y rx sx xy
    exact move (an_sum_axis w rx (am_null w) xy) ((rc_add_zero w am_refl).mp xy) sx
  have ge : Good e := by
    refine ⟨am_unit,?_⟩
    intro x y rx sx xy
    have ry := an_sum_axis w rx am_unit xy
    rcases frame_cases w pin with tr|flip
    · obtain ⟨b,xb⟩ := w.2.1.1 x
      exact move ry (g.single (tr xb) xy) (shift x b sx xb)
    obtain ⟨a,xa,ax⟩ := g.inverse x
    obtain ⟨b,ab⟩ := w.2.1.1 a
    obtain ⟨c,xc,ca⟩ := root_opposite w pin h rx xa
    have ay := az_rotate w ax xy (zero e).1
    exact move ry (g.cancel (flip ab) ay am_refl) (shift a b (step c a (step x c sx xc) ca) ab)
  have rot {a b : X} (ga : Good a) (ab : H a b) : Good b := by
    refine ⟨am_closed w (mul ab) ga.1,?_⟩
    intro x y rx sx xy
    obtain ⟨u,xu⟩ := pair.1.1 x
    obtain ⟨v,uv⟩ := pair.1.1 u
    obtain ⟨p,vp⟩ := pair.1.1 v
    obtain ⟨t,pt⟩ := pair.1.1 p
    have px := am_move w (mul pt) am_refl am_refl (am_rev (root_period w h xu uv vp pt).1)
    have rp := am_closed w (mul vp) (am_closed w (mul uv) (am_closed w (mul xu) rx))
    have sp := step v p (step u v (step x u sx xu) uv) vp
    obtain ⟨q,pq⟩ := g.reversible.toProbeSum.total p a
    obtain ⟨r,qr⟩ := pair.1.1 q
    have xr := ag_distrib w pq px (mul ab) (mul qr)
    exact move (an_sum_axis w rx (am_closed w (mul ab) ga.1) xy)
      (g.single xr xy) (step q r (ga.2 p q rp sp pq) qr)
  have add : ∀ a b c, Good a → Good b → IntrinsicSum Q a b c → Good c := by
    intro a b c ga gb abc
    refine ⟨an_sum_axis w ga.1 gb.1 abc,?_⟩
    intro x y rx sx xy
    obtain ⟨p,xp⟩ := g.reversible.toProbeSum.total x a
    obtain ⟨r,pr⟩ := g.reversible.toProbeSum.total p b
    exact move (an_sum_axis w rx (an_sum_axis w ga.1 gb.1 abc) xy)
      (g.assoc xp abc pr xy) (gb.2 p r (an_sum_axis w rx ga.1 xp) (ga.2 x p rx sx xp) pr)
  have neg : ∀ a b, Good a → IntrinsicSum Q a b o → Good b := by
    intro a b ga ab
    obtain ⟨c,ac,cb⟩ := root_opposite w pin h ga.1 ab
    exact rot (rot ga ac) cb
  exact (gaussian_span w hz Good go ge (rot ge ei) add neg).2 o z (am_null w) so (zero z).1

#print axioms frame_translation
#print axioms frame_cases
#print axioms walk_lattice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
