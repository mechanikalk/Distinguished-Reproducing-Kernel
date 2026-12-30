import RHOverlapSupport

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w : X}

variable {P : X → X → Prop}

variable (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include axis

/-- A motion which sends the reference to a contact of x can
    serve at every simultaneous image. The same witness works
    for all relabellings. -/
theorem overlap_uniform (kk : Q k k)
    (p : Contact.Paired Q H G) (kb : H k b) (kx : G k x) (bx : Q b x)
    (sym : ∀ x y, Q x y → Q y x) :
    ∃ P R, Contact.Paired Q P R ∧
    ∀ A B, Contact.Paired Q A B → ∀ i u v, A k i → A b u → P i v → Contact.Row Q u v := by
  have ax := (p.2.1.2.2 kx k).mp (.inl am_refl)
  obtain ⟨T,t,read⟩ := axis k x b kk ax (sym _ _ bx)
  have pairT := views_paired sym t
  have m := repeat_paired.mpr (sc_swap sym (repeat_paired.mp pairT))
  have hit := directional_cross sym kk pairT (directional_expand sym t
    (x:=x) (e:=k) (fun _ s a _ => overlap_full sym ax t read s a))
  have pair := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
  refine ⟨_,_,pair,?_⟩
  rintro A B q i u v ki bu ⟨w,iw,wv⟩
  obtain ⟨j,xj⟩ := q.2.1.1 x
  have ku := (q.1.2.2 bu k).mp ((p.1.2.2 kb k).mp (.inl am_refl))
  have uv := (m.1.2.2 wv u).mp ((m.1.2.2 iw u).mp
    ((q.1.2.2 ki u).mp (local_incidence ku)))
  exact ge_touch (frame_direction.mp uv) ((q.2.2 bu xj).mp bx) (hit A B q i j w v ki xj iw wv)

/-- Changes agreeing on the reference have equal rows at every
    point reached from the reference. -/
theorem overlap_pin (sym : ∀ x y, Q x y → Q y x)
    (kk : Q k k) (p : Contact.Paired Q H G) (kb : H k b)
    (q : Contact.Paired Q A B) (r : Contact.Paired Q P R)
    (ki : A k i) (kj : P k j) (bu : A b u) (bv : P b v) (ij : Contact.Row Q i j) :
    Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := overlap_uniform axis kk p kb kx ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ia⟩ := m.1.1 i
  obtain ⟨c,jc⟩ := m.1.1 j
  exact am_trans (all _ _ q _ _ _ ki bu ia)
    (am_trans (contactlaw_image m ij ia jc) (am_rev (all _ _ r _ _ _ kj bv jc)))

/-- Uniform positive contact forces the two orders to agree at k.
    The proof uses neither a prescribed group nor full cell agreement. -/
theorem overlap_exchange (sym : ∀ x y, Q x y → Q y x)
    (kk : Q k k) (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (kb : H k b) (ki : A k i) (bu : A b u) (iv : H i v) : Contact.Row Q u v := by
  obtain ⟨x,kx⟩ := p.2.1.1 k
  obtain ⟨_,_,m,all⟩ := overlap_uniform axis kk p kb kx ((p.2.2 kb kx).mp kk) sym
  obtain ⟨a,ka⟩ := m.1.1 k
  obtain ⟨c,ic⟩ := m.1.1 i
  have ba := all Eq Eq (repeat_paired.mpr (sc_refl Q)) k b a rfl rfl ka
  exact am_trans (all _ _ q _ _ _ ki bu ic)
    (overlap_pin axis sym kk q ki m p ka kb ic iv (am_rev ba))

/-- Transport exchange at a reference to every live point.
    The test of two distinct units has not been used. -/
theorem overlap_live_exchange (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (xt : Q x t) (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (xb : H x b) (xi : A x i) (bu : A b u) (iv : H i v) : Contact.Row Q u v := by
  have sym := bare_symmetric bare
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,r,h⟩ := overlap_reach axis sym ee ex xt
  obtain ⟨d,ed⟩ := p.1.1 e
  obtain ⟨l,dl⟩ := r.1.1 d
  obtain ⟨m,lm⟩ := q.1.1 l
  have bl := overlap_exchange axis sym ee p r ed h dl xb
  have other := repeat_paired.mpr (sc_join (repeat_paired.mp r) (repeat_paired.mp q))
  have mv := overlap_exchange axis sym ee p other ed ⟨x,h,xi⟩ ⟨l,dl,lm⟩ iv
  exact am_trans (contactlaw_image q (am_rev bl) bu lm) mv

/-- Exchange everywhere. A positive answer in either order supplies
    its own live input, so no row classification is needed. -/
theorem overlap_commute (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (r : SameViews Q R) (s : SameViews Q S) (x y : X) :
    ReadThrough Q R S x y ↔ ReadThrough Q S R x y := by
  have sym := bare_symmetric bare
  have p := views_paired sym r
  have q := views_paired sym s
  obtain ⟨b,xb⟩ := p.1.1 x
  obtain ⟨i,xi⟩ := q.1.1 x
  obtain ⟨u,bu⟩ := q.1.1 b
  obtain ⟨v,iv⟩ := p.1.1 i
  have left := (views_through (y:=y) s xb).trans (bu y)
  have right := (views_through (y:=y) r xi).trans (iv y)
  refine left.trans (Iff.trans ?_ right.symm)
  constructor
  · intro uy
    obtain ⟨j,jy⟩ := q.2.1.2.1 y
    obtain ⟨a,aj⟩ := p.2.1.2.1 j
    have xa := (p.2.2 xb aj).mpr ((q.2.2 bu jy).mpr uy)
    exact (overlap_live_exchange axis bare xa p q xb xi bu iv y).mp uy
  intro vy
  obtain ⟨j,jy⟩ := p.2.1.2.1 y
  obtain ⟨a,aj⟩ := q.2.1.2.1 j
  have xa := (q.2.2 xi aj).mpr ((p.2.2 iv jy).mpr vy)
  exact (overlap_live_exchange axis bare xa p q xb xi bu iv y).mpr vy

#print axioms overlap_uniform
#print axioms overlap_pin
#print axioms overlap_exchange
#print axioms overlap_live_exchange
#print axioms overlap_commute
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
