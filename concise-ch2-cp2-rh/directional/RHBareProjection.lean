import RHViewsForward

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f g : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

theorem bare_symmetric : ∀ x y, Q x y → Q y x := by
  apply views_symmetry (Q:=Q) (fun _ _ _ => True)
  intro x k t
  apply (bare x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz⟩
    exact ⟨o,d,z,zero,l,r,tz,True.intro⟩
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact ⟨o,d,z,zero,l,r,tz⟩

theorem bare_projection_cancel (link : ActiveLink Q x y x z) : Contact.Row Q y z := by
  have go {u v s : X} (l : ActiveLink Q x u x v) (us : Q u s) : Q v s := by
    obtain ⟨o,d,w,zero,left,rest⟩ := (bare x u s).mp us
    exact (bare x v s).mpr ⟨o,d,w,zero,active_join (active_rev l) left,rest⟩
  exact fun _ => ⟨go link,go (active_rev link)⟩

/-- A joint projection keeping its first row can only rename the second. -/
theorem bare_project (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t))
    (xy : Contact.Agree Q f x y) (ex : Contact.A Q e x)
    (eb : Contact.A Q e b) (yb : Contact.Agree Q k y b) :
    Contact.Row Q y b :=
  bare_projection_cancel bare (x:=x) (fun _ good =>
    good e ee f i fi off k x y x b active xy ex eb (fun _ _ => Iff.rfl) yb)

/-- Apply the link invariant to a pair starting at a blank. -/
theorem bare_cover (hit : Q y t) :
    ∃ e f i, Q e e ∧ Contact.A Q e y ∧ Q f i ∧ ∀ a, Contact.A Q e a → ¬ Q f a := by
  obtain ⟨o,_,_,zero,_⟩ := (bare y y t).mp hit
  obtain ⟨w,d,_,blank,link,_⟩ := (bare o y t).mp hit
  let B := fun r s => Origin Q s ∨ (Origin Q r →
    ∃ e f i, Q e e ∧ Contact.A Q e s ∧ Q f i ∧ ∀ u, Contact.A Q e u → ¬ Q f u)
  have same : B o y ↔ B d w := by
    apply link
    intro e ee f i fi off k r s p q active rs _ eq _ sq
    refine ⟨fun _ => .inr (fun _ => ⟨e,f,i,ee,eq,fi,off⟩),fun _ => .inr ?_⟩
    intro zr
    have er : Contact.A Q e r := .inr (fun ⟨u,_,ru⟩ => zr u ru)
    have row := bare_project bare ee fi off active rs er eq sq
    exact ⟨e,f,i,ee,views_replace eq (fun u => (row u).symm),fi,off⟩
  exact ((same.mpr (.inl blank)).resolve_left (fun zy => zy t hit)) zero

/-- Any active direction separates all rows on the projecting axis. -/
theorem bare_separate (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t))
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (same : Contact.Agree Q k a b) :
    Contact.Row Q a b :=
  bare_project bare ee fi off active (x:=a) (fun _ _ => Iff.rfl) ea eb same

/-- Common contact forces agreement on its direction. -/
theorem bare_meeting_reading (xt : Q x t) (yt : Q y t) : Contact.Agree Q t x y := by
  have sym := bare_symmetric bare
  intro a ta
  rcases ta with row|apart
  · exact ⟨fun _ => sym a y ((row y).mpr (sym y t yt)),
      fun _ => sym a x ((row x).mpr (sym x t xt))⟩
  exact ⟨fun xa => (apart ⟨x,sym x t xt,sym x a xa⟩).elim,
    fun ya => (apart ⟨y,sym y t yt,sym y a ya⟩).elim⟩

theorem bare_meet (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ea : Contact.A Q e a) (eb : Contact.A Q e b) (at' : Q a t) (bt : Q b t) :
    Contact.Row Q a b :=
  bare_separate bare ee fi off (k:=t)
    (fun quiet => quiet a ea (bare_symmetric bare a t at')) ea eb
    (bare_meeting_reading bare at' bt)

/-- Every live row on the axis is detected by each active direction.
    The conclusion is the negation of silence, constructively. -/
theorem bare_active (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (active : ¬ (∀ t, Contact.A Q e t → ¬ Q k t))
    (ex : Contact.A Q e x) (xt : Q x t) :
    ¬ (∀ a, Contact.A Q k a → ¬ Q x a) := by
  obtain ⟨o,_,_,zero,_⟩ := (bare x x t).mp xt
  intro silent
  have eo : Contact.A Q e o := .inr (fun ⟨u,_,ou⟩ => zero u ou)
  have same : Contact.Agree Q k x o :=
    fun u ku => ⟨fun xu => (silent u ku xu).elim,fun ou => (zero u ou).elim⟩
  exact zero t ((bare_separate bare ee fi off active ex eo same t).mp xt)

/-- If a live row is silent on k, then k is silent on every
    projecting axis covering that row. -/
theorem bare_silent (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ex : Contact.A Q e x) (xt : Q x t)
    (silent : ∀ a, Contact.A Q k a → ¬ Q x a) :
    ∀ a, Contact.A Q e a → ¬ Q k a :=
  fun a ea ka => bare_active bare ee fi off (k:=k) (fun miss => miss a ea ka) ex xt silent

theorem bare_polar (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t) :
    ∃ g, Q g g ∧ Contact.A Q g f ∧ (∀ t, Contact.A Q e t → ¬ Q g t) ∧
      (∀ t, Contact.A Q g t → ¬ Q e t) := by
  obtain ⟨g,h,j,gg,gf,hj,away⟩ := bare_cover bare fi
  have other := bare_silent bare gg hj away gf fi off
  exact ⟨g,gg,gf,bare_silent bare ee fi off (x:=e) (.inl (fun _ => Iff.rfl)) ee other,other⟩

theorem bare_unit (live : ∃ x y, Q x y) :
    ∃ e f, Q e e ∧ Q f f ∧ (∀ t, Contact.A Q e t → ¬ Q f t) ∧
      (∀ t, Contact.A Q f t → ¬ Q e t) := by
  obtain ⟨x,y,xy⟩ := live
  obtain ⟨e,f,i,ee,_,fi,off⟩ := bare_cover bare xy
  obtain ⟨g,gg,_,left,right⟩ := bare_polar bare ee fi off
  exact ⟨e,g,ee,gg,left,right⟩

/-- Two rows silent on the same live direction and sharing a
    positive column coincide. The reference need not be a unit. -/
theorem bare_silent_meet (fi : Q f i)
    (left : ∀ t, Contact.A Q f t → ¬ Q x t)
    (right : ∀ t, Contact.A Q f t → ¬ Q y t)
    (xt : Q x t) (yt : Q y t) : Contact.Row Q x y := by
  obtain ⟨e,h,j,ee,ex,hj,off⟩ := bare_cover bare xt
  have ef := bare_silent bare ee hj off ex xt left
  have same : Contact.Agree Q f x y := fun a fa =>
    ⟨fun xa => (left a fa xa).elim,fun ya => (right a fa ya).elim⟩
  have row := bare_project bare ee fi ef (k:=t)
    (fun quiet => quiet x ex (bare_symmetric bare x t xt)) same
    ex ex (bare_meeting_reading bare yt xt)
  exact fun a => (row a).symm

/-- The two transverse directions detect the blank row jointly. -/
theorem bare_transverse_blank (ee : Q e e) (fi : Q f i)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (left : ∀ a, Contact.A Q e a → ¬ Q x a)
    (right : ∀ a, Contact.A Q f a → ¬ Q x a) : Origin Q x := by
  obtain ⟨o,_,_,zero,_⟩ := (bare x e e).mp ee
  have eo : Contact.A Q e o := .inr (fun ⟨a,_,oa⟩ => zero a oa)
  have ox : Contact.Agree Q f o x := fun a fa =>
    ⟨fun oa => (zero a oa).elim,fun xa => (right a fa xa).elim⟩
  have xo : Contact.Agree Q e x o := fun a ea =>
    ⟨fun xa => (left a ea xa).elim,fun oa => (zero a oa).elim⟩
  have row := bare_project bare ee fi off (k:=e)
    (fun silent => silent e (.inl (fun _ => Iff.rfl)) ee) ox eo eo xo
  exact fun a xa => zero a ((row a).mp xa)

#print axioms bare_symmetric
#print axioms bare_projection_cancel
#print axioms bare_project
#print axioms bare_cover
#print axioms bare_separate
#print axioms bare_meeting_reading
#print axioms bare_meet
#print axioms bare_active
#print axioms bare_silent
#print axioms bare_polar
#print axioms bare_unit
#print axioms bare_silent_meet
#print axioms bare_transverse_blank
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
