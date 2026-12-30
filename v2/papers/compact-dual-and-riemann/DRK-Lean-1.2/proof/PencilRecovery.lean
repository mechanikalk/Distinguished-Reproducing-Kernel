import AxisReadings

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH

/-! ## RHViewsForward -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S H G A B : X → X → Prop}
variable {x y u v i j k z o e f : X}

/-- Read all the contacts back in reverse. Symmetry follows
    before evaluating the final test or constructing any motions. -/
theorem views_symmetry (F : X → X → X → Prop)
    (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧ F z x o) :
    ∀ x y, Q x y → Q y x := by
  intro a b ab
  obtain ⟨o,d,c,_,l,r,bc,_⟩ := (ret a a b).mp ab
  obtain ⟨p,s,u,zero,left,right,cu,test⟩ := (ret b b c).mp bc
  obtain ⟨w,v,t,blank,m,rest⟩ := (ret a c u).mp cu
  have au := (ret a a u).mpr ⟨w,v,t,blank,active_join (active_join l r) m,rest⟩
  exact (ret b b a).mpr ⟨p,s,u,zero,left,right,au,test⟩

section
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
include ret

/-- The old normalized comparison is now a conclusion. -/
theorem views_forward :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have sym := views_symmetry (Q:=Q) (fun z x o => Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j) ret
  apply active_forward
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mp⟩
  rintro ⟨o,d,z,zero,l,r,tz,test⟩
  exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mpr⟩

/-- A unit exists in exactly the nonempty case. At every unit one
    second mark works for both motions and for every direction. -/
theorem views_motion_laws :
    ((∃ x y, Q x y) ↔ ∃ e, Q e e) ∧
    (∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k) ∧
    ∀ e, Q e e → ∃ f, Q f f ∧
      (∀ x, ∃ u v, LocalStep Q e f x u ∧ PathTurn Q f e x v) ∧
      (∀ k x y u v, LocalStep Q e f x u → LocalStep Q e f y v →
        (Contact.Agree Q k x y ↔ Contact.Agree Q k u v)) ∧
      hs_perp_motion Q (PathTurn Q f e) ∧ PathTurn Q f e f e ∧
      ∀ x y, PathTurn Q f e x y ↔
        ∃ z u, PathTurn Q f e y z ∧ PathTurn Q f e z u ∧ PathTurn Q f e u x := by
  have old := views_forward ret
  obtain ⟨mark,point⟩ := before_selection_point old
  refine ⟨mark,point,?_⟩
  intro e ee
  obtain ⟨_,f,ff,_,_,each,agree,rot,fe,inv⟩ := before_selection_at old ee
  exact ⟨f,ff,each,agree,rot,fe,inv⟩

end

theorem views_equivalent :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) := by
  refine ⟨views_forward,?_⟩
  intro old x k t
  have sym := (opposed_split old).1
  apply (active_equivalent.mpr old x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,test⟩
    exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mpr⟩
  rintro ⟨o,d,z,zero,l,r,tz,test⟩
  exact ⟨o,d,z,zero,l,r,tz,test.imp_right (views_cross sym).mp⟩

end

/-! ## RHBareProjection -/
section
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

end

/-! ## RHProjectionPoint -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f u v d o : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- Both slots coincide as rows before a chain of joint projections
    exactly when they do afterwards. For the reverse direction use
    the same projection with the first input repeated. -/
theorem projection_diagonal (link : ActiveLink Q x y u v) :
    Contact.Row Q x y ↔ Contact.Row Q u v := by
  apply link (Contact.Row Q)
  intro e ee f i fi off k r s a b active rs ea eb ra sb
  constructor
  · intro row
    exact bare_separate bare ee fi off active ea eb
      (fun t kt => (ra t kt).symm.trans ((row t).trans (sb t kt)))
  intro row
  have edge : ActiveLink Q r s a b :=
    fun _ good => good e ee f i fi off k r s a b active rs ea eb ra sb
  have twin : ActiveLink Q r r a b :=
    fun _ good => good e ee f i fi off k r r a b active (fun _ _ => Iff.rfl) ea eb ra
      (fun t kt => (ra t kt).trans (row t))
  exact bare_projection_cancel bare (active_join twin (active_rev edge))

end

/-! ## RHProjectionDifference -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f u v d o w : X}

/-- Reversing the two slots of every projection preserves the link. -/
theorem projection_flip (link : ActiveLink Q x y u v) : ActiveLink Q y x v u :=
  fun B good => link (fun a b => B b a)
    (fun e ee f i fi off k r s a b active rs ea eb ra sb =>
      good e ee f i fi off k s r b a active (fun t ft => (rs t ft).symm) eb ea sb ra)

/-- A pair linked to a different second row can be renamed freely.
    The invariant allows an exception only at the far endpoint.
    At either end of a single projection one can change both names. -/
theorem projection_rename (link : ActiveLink Q x y u v) (diff : ¬ Contact.Row Q y v)
    (xa : Contact.Row Q x a) (yb : Contact.Row Q y b) : ActiveLink Q x y a b := by
  let P := fun r s => Contact.Row Q s v ∨
    ∀ p q, Contact.Row Q r p → Contact.Row Q s q → ActiveLink Q r s p q
  have same : P x y ↔ P u v := by
    apply link
    intro e ee f i fi off k r s m n active rs em en rm sn
    have edge : ActiveLink Q r s m n :=
      fun _ good => good e ee f i fi off k r s m n active rs em en rm sn
    constructor
    · intro _
      right
      intro p q mp nq
      apply active_join (active_rev edge)
      exact fun _ good => good e ee f i fi off k r s p q active rs
        (views_replace em mp) (views_replace en nq)
        (fun t kt => (rm t kt).trans (mp t)) (fun t kt => (sn t kt).trans (nq t))
    intro _
    right
    intro p q rp sq
    apply active_join edge
    apply active_rev
    exact fun _ good => good e ee f i fi off k p q m n active
      (fun t ft => (rp t).symm.trans ((rs t ft).trans (sq t))) em en
      (fun t kt => (rp t).symm.trans (rm t kt)) (fun t kt => (sq t).symm.trans (sn t kt))
  exact ((same.mpr (.inl (fun _ => Iff.rfl))).resolve_left diff) a b xa yb

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
    ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- Every point can be displaced by subtracting a live row, using
    any given name of the blank as the second output. -/
theorem projection_difference (zero : Origin Q o) (kt : Q k t) (x : X) :
    ∃ d, ActiveLink Q x k d o := by
  obtain ⟨w,d,_,blank,link,_⟩ := (bare x k t).mp kt
  have diff : ¬ Contact.Row Q w k := fun same => blank t ((same t).mpr kt)
  have wo : Contact.Row Q w o :=
    fun i => ⟨fun h => (blank i h).elim,fun h => (zero i h).elim⟩
  exact ⟨d,active_join link (projection_rename (active_rev link) diff (fun _ => Iff.rfl) wo)⟩

/-- The displacement vanishes exactly on the diagonal, with no
    liveness test on either input. -/
theorem projection_zero (zero : Origin Q o) (link : ActiveLink Q x y d o) :
    Origin Q d ↔ Contact.Row Q x y := by
  apply Iff.trans _ (projection_diagonal bare link).symm
  exact ⟨fun z i => ⟨fun h => (z i h).elim,fun h => (zero i h).elim⟩,
    fun row i h => zero i ((row i).mp h)⟩

/-- A common ordered pair fixes its first output at a fixed second
    output. This cancellation also applies to nonblank endpoints. -/
theorem projection_unique (left : ActiveLink Q x y u o) (right : ActiveLink Q x y v o) :
    Contact.Row Q u v :=
  bare_projection_cancel bare (projection_flip (active_join (active_rev left) right))

/-- The value is independent of the name used for the blank.
    Two pairs have the same difference exactly when linked. -/
theorem projection_compare (zero : Origin Q o) (blank : Origin Q w) (yt : Q y t)
    (left : ActiveLink Q x y a o) (right : ActiveLink Q u v b w) :
    ActiveLink Q x y u v ↔ Contact.Row Q a b := by
  have diff : ¬ Contact.Row Q o y := fun same => zero t ((same t).mpr yt)
  have ow : Contact.Row Q o w :=
    fun i => ⟨fun h => (zero i h).elim,fun h => (blank i h).elim⟩
  constructor
  · intro link
    have other : ActiveLink Q x y a w :=
      active_join left (projection_rename (active_rev left) diff (fun _ => Iff.rfl) ow)
    exact projection_unique bare other (active_join link right)
  intro ab
  exact active_join left (active_join (projection_rename (active_rev left) diff ab ow)
    (active_rev right))

/-- Conjugating a displacement by reversal gives its opposite.
    Reversal twice gives the original row. -/
theorem projection_opposite (zero : Origin Q o) (kt : Q k t) :
    ∃ n, ActiveLink Q o k n o ∧ ¬ Origin Q n ∧
      ∀ m, ActiveLink Q o n m o ↔ Contact.Row Q k m := by
  obtain ⟨n,l⟩ := projection_difference bare zero kt o
  have live : ¬ Origin Q n := fun z => zero t (((projection_zero bare zero l).mp z t).mpr kt)
  have reverse := active_rev (projection_flip l)
  refine ⟨n,l,live,fun m => ⟨projection_unique bare reverse,?_⟩⟩
  intro km
  exact active_join reverse (projection_rename (active_rev reverse)
    (fun same => live (fun i h => zero i ((same i).mpr h))) km (fun _ => Iff.rfl))

end

/-! ## RHViewsFixed -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e : X}

theorem views_self (Q : X → X → Prop) : SameViews Q Q :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem views_substitute (h : ∀ x y, R x y ↔ S x y) (k : X) (p : X → Prop) :
    VisibleRows R k p → VisibleRows S k p := by
  rintro ⟨x,kx,row⟩
  exact ⟨x,views_by_columns (fun i => ⟨i,fun t => (h t i).symm⟩) kx,
    fun t => (h x t).symm.trans (row t)⟩

theorem views_congr (m : SameViews Q R) (h : ∀ x y, R x y ↔ S x y) : SameViews Q S := by
  have eq {A B : X → X → Prop} (ab : ∀ x y, A x y ↔ B x y) (k : X) (p : X → Prop) :
      VisibleRows A k p ↔ VisibleRows B k p :=
    ⟨views_substitute ab k p,views_substitute (fun x y => (ab x y).symm) k p⟩
  exact ⟨fun k p => (m.1 k p).trans (eq h k p),
    fun k p => (m.2 k p).trans (eq (fun x y => h y x) k p)⟩

section
variable (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
include ret

/-- Reading any table at the corresponding names in a second table
    preserves every entry. No particular unit is prescribed. -/
theorem views_invariant (m : SameViews Q R) (s : SameViews Q S)
    (zi : ∀ t, S z t ↔ Q i t) (xj : ∀ t, Q t x ↔ S t j) : R z x ↔ R i j := by
  have old := views_forward ret
  have joint := unitrow_joint.mp (axisread_extract (opposed_forward old))
  have sym := unitrow_symmetry joint
  have p := views_paired sym m
  obtain ⟨a,za⟩ := p.1.1 z
  obtain ⟨b,ib⟩ := p.1.1 i
  have useUnit {c d : X} (cd : Q c d) : Q a x ↔ Q b j := by
    obtain ⟨_,_,_,ee,_⟩ := unitrow_cover joint.2 cd
    exact (reread_invariant.mp (unitrow_order joint ee) _ _ (views_paired sym s)
      z x i j zi xj) _ _ p a b za ib
  exact (za x).trans (Iff.trans ⟨fun ax => (useUnit ax).mp ax,
    fun bj => (useUnit bj).mpr bj⟩ (ib j).symm)

/-- Any table with the specified views is the result of a repeated
    reading. The same witness works for the whole table at once. -/
theorem views_root (live : ∃ x y, Q x y) (m : SameViews Q R) :
    ∃ T, SameViews Q T ∧ ∀ x y, R x y ↔ ReadThrough Q T T x y := by
  have sym := (opposed_split (views_forward ret)).1
  obtain ⟨e,ee⟩ := (views_motion_laws ret).1.mp live
  have cells := (before_selection_tests (views_forward ret) ee).1
  obtain ⟨H,G,p,first,_,_,_⟩ := reread_square cells _ _ (views_paired sym m)
  obtain ⟨T,t,row,_⟩ := views_table sym p
  refine ⟨T,t,?_⟩
  intro x y
  obtain ⟨v,xv⟩ := views_row (views_reverse m) x
  obtain ⟨w,xw,wv⟩ := first x v xv
  have ans := (xv y).trans (row w v wv y).symm
  refine ⟨fun xy => ⟨w,row x w xw,ans.mp xy⟩,?_⟩
  rintro ⟨u,xu,uy⟩
  have uw : Contact.Row Q u w := fun b => (xu b).symm.trans (row x w xw b)
  exact ans.mpr ((views_equal t uw y).mp uy)

end

end

/-! ## RHViewsProduct -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T : X → X → Prop}
variable {x y u v i j k z o : X}

theorem views_through (s : SameViews Q S) (xi : ∀ a, R x a ↔ Q i a) :
    ReadThrough Q R S x y ↔ S i y := by
  refine ⟨?_,fun iy => ⟨i,xi,iy⟩⟩
  rintro ⟨j,xj,jy⟩
  exact (views_equal s (x:=j) (y:=i) (fun t => (xj t).symm.trans (xi t)) y).mp jy

theorem views_through_column (r : SameViews Q R) (yj : ∀ a, Q a y ↔ S a j) :
    ReadThrough Q R S x j ↔ R x y := by
  constructor
  · rintro ⟨i,xi,ij⟩
    exact (xi y).mpr ((yj i).mpr ij)
  intro xy
  obtain ⟨i,xi⟩ := views_row (views_reverse r) x
  exact ⟨i,xi,(yj i).mp ((xi y).mp xy)⟩

theorem views_product (sym : ∀ a b, Q a b → Q b a)
    (r : SameViews Q R) (s : SameViews Q S) : SameViews Q (ReadThrough Q R S) := by
  have p := views_paired sym r
  have q := views_paired sym s
  have join := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
  obtain ⟨W,w,row,_⟩ := views_table sym join
  apply views_congr w
  intro x y
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ij⟩ := q.1.1 i
  exact (row x j ⟨i,xi,ij⟩ y).trans (ij y).symm |>.trans (views_through s xi).symm

/-- Reading at Q recovers the entire output for admissible tables. -/
theorem views_right_unit (r : SameViews Q R) (z x : X) :
    ReadThrough Q R Q z x ↔ R z x :=
  views_through_column r (y:=x) (fun _ => Iff.rfl)

theorem views_commute_iff (t : SameViews Q T) (s : SameViews Q S) :
    (∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) ↔
    (∀ z x i j, (∀ a, S z a ↔ Q i a) → (∀ a, Q a x ↔ S a j) → (T z x ↔ T i j)) := by
  constructor
  · intro swap z x i j zi xj
    exact (views_through_column t xj).symm.trans ((swap z j).trans (views_through t zi))
  intro same z j
  obtain ⟨x,jx⟩ := views_row (views_transpose (views_reverse s)) j
  obtain ⟨i,zi⟩ := views_row (views_reverse s) z
  have xj : ∀ a, Q a x ↔ S a j := fun a => (jx a).symm
  exact (views_through_column t xj).trans ((same z x i j zi xj).trans (views_through t zi).symm)

/-- Composition is associative even for repeated row names. -/
theorem views_associate (r : SameViews Q R) (s : SameViews Q S) (t : SameViews Q T)
    (sym : ∀ a b, Q a b → Q b a) (x y : X) :
    ReadThrough Q (ReadThrough Q R S) T x y ↔ ReadThrough Q R (ReadThrough Q S T) x y := by
  obtain ⟨i,xi⟩ := views_row (views_reverse r) x
  obtain ⟨j,ij⟩ := views_row (views_reverse s) i
  have matchRow : ∀ a, ReadThrough Q R S x a ↔ Q j a :=
    fun a => (views_through s xi).trans (ij a)
  exact (views_through t matchRow).trans
    ((views_through (views_product sym s t) xi).trans (views_through t ij)).symm

theorem views_square_invariant (t : SameViews Q T) (s : SameViews Q S)
    (central : ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)
    (zi : ∀ a, S z a ↔ Q i a) (xj : ∀ a, Q a x ↔ S a j)
    (iu : ∀ a, T i a ↔ Q u a) : ReadThrough Q T T z x ↔ T u j := by
  obtain ⟨v,zv⟩ := views_row (views_reverse t) z
  have vu : ∀ a, S v a ↔ Q u a := fun a => (views_through s zv).symm.trans
    ((central z a).trans ((views_through t zi).trans (iu a)))
  exact (views_through t zv).trans ((views_commute_iff t s).mp central v x u j vu xj)

/-- In a nonempty returning table the family is exactly the
    squares of its central elements, with equalities on all entries. -/
theorem views_center (ret : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j))
    (live : ∃ x y, Q x y) : ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y := by
  have sym := (opposed_split (views_forward ret)).1
  intro R
  constructor
  · intro r
    obtain ⟨T,t,sq⟩ := views_root ret live r
    exact ⟨T,t,sq,fun S s => (views_commute_iff t s).mpr
      (fun _ _ _ _ => views_invariant ret t s)⟩
  rintro ⟨T,t,sq,_⟩
  exact views_congr (views_product sym t t) (fun x y => (sq x y).symm)

/-- The forward implication needs only generation of the views.
    Neither the existence of a unit nor any selection lemma is used. -/
theorem views_from_joint (once : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x))
    (generation : (∃ x y, Q x y) → ∀ R, SameViews Q R → ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j) := by
  have sym := views_symmetry (Q:=Q)
    (fun z x o => Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x) once
  intro x k t
  apply (once x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨R,m,zx⟩⟩
    · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
    obtain ⟨T,n,sq,central⟩ := generation ⟨t,z,tz⟩ R m
    refine ⟨o,d,z,zero,l,r,tz,.inr ⟨T,n,?_⟩⟩
    intro S s i j u zi xj iu
    exact (views_square_invariant n s (central S s) zi xj iu).mp ((sq z x).mp zx)
  rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨T,n,hit⟩⟩
  · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
  obtain ⟨u,zu⟩ := views_row (views_reverse n) z
  have ux := hit Q (views_self Q) z x u (fun _ => Iff.rfl) (fun _ => Iff.rfl) zu
  exact ⟨o,d,z,zero,l,r,tz,.inr ⟨_,views_product sym n n,u,zu,ux⟩⟩

/-- Entry return and family return characterize the same tables. -/
theorem views_criterion :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    ((∃ x y, Q x y) → ∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧
        ∀ S, SameViews Q S → ∀ i j u, (∀ a, S z a ↔ Q i a) →
          (∀ a, Q a x ↔ S a j) → (∀ a, R i a ↔ Q u a) → R u j)) := by
  refine ⟨fun h => views_from_joint h.1 (fun live R => (h.2 live R).mp),?_⟩
  intro ret
  have sym := (opposed_split (views_forward ret)).1
  refine ⟨?_,views_center ret⟩
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨T,n,hit⟩⟩
    · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
    obtain ⟨u,zu⟩ := views_row (views_reverse n) z
    have ux := hit Q (views_self Q) z x u (fun _ => Iff.rfl) (fun _ => Iff.rfl) zu
    exact ⟨o,d,z,zero,l,r,tz,.inr ⟨_,views_product sym n n,u,zu,ux⟩⟩
  rintro ⟨o,d,z,zero,l,r,tz,quiet|⟨R,m,zx⟩⟩
  · exact ⟨o,d,z,zero,l,r,tz,.inl quiet⟩
  obtain ⟨T,n,sq,central⟩ := (views_center ret ⟨t,z,tz⟩ R).mp m
  refine ⟨o,d,z,zero,l,r,tz,.inr ⟨T,n,?_⟩⟩
  intro S s i j u zi xj iu
  exact (views_square_invariant n s (central S s) zi xj iu).mp ((sq z x).mp zx)

end

/-! ## RHDirectionalCross -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
variable {X : Type} {Q S T H G A B : X → X → Prop}
variable {x y u v i j k z e a b c d p r s t w : X}

/-- Expand the two evaluations at an arbitrary test. Only columns
    of the reference direction have to agree. -/
theorem directional_expand (sym : ∀ x y, Q x y → Q y x) (m : SameViews Q T)
    (read : ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
      (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    let H (z i : X) := ∀ a, T z a ↔ Q i a
    ∀ A B, Contact.Paired Q A B → ∀ j b c d, A x j → H e b → A b c → H c d →
      ∀ a, Contact.A Q e a → (Q j a ↔ Q d a) := by
  intro H A B p j b c d xj eb bc cd a ea
  obtain ⟨S,s,row,_⟩ := views_table sym p
  have left := views_through (y:=a) (views_product sym s m) eb
  have right := views_through (y:=a) m (row b c bc)
  exact (row x j xj a).symm.trans
    ((read S s a ea).trans (left.trans (right.trans (cd a))))

/-- Rearrange an arbitrary pair using three instances of the same
    comparison. The first changes are inverse, inverse followed by B,
    and B. This forces the uniform crossing without assuming it. -/
theorem directional_cross (sym : ∀ x y, Q x y → Q y x) (ee : Q e e)
    (m : Contact.Paired Q H G) (test : ∀ A B, Contact.Paired Q A B → ∀ j b c d, A x j → H e b → A b c → H c d →
      ∀ a, Contact.A Q e a → (Q j a ↔ Q d a)) :
    ∀ A B, Contact.Paired Q A B → ∀ i j u v, A e i → B x j → G i u → G u v → Q v j := by
  intro A B p i j u v ei xj iu uv
  have inv := repeat_paired.mpr (rb_shift_back (repeat_paired.mp m))
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  have both := repeat_paired.mpr (sc_join (repeat_paired.mp inv) (repeat_paired.mp swap))
  obtain ⟨h,eh⟩ := m.1.1 e
  obtain ⟨r,rx⟩ := m.1.2.1 x
  obtain ⟨b,eb⟩ := p.2.1.1 e
  obtain ⟨c,bc⟩ := m.1.1 b
  obtain ⟨n,rn⟩ := p.2.1.1 r
  obtain ⟨w,wu⟩ := p.1.2.1 u
  obtain ⟨l,hl⟩ := p.2.1.1 h
  obtain ⟨d,ld⟩ := m.1.1 l
  have eu := (m.2.1.2.2 iu e).mp ((p.1.2.2 ei e).mp (.inl (fun _ => Iff.rfl)))
  have ev := (m.2.1.2.2 uv e).mp eu
  have ew := (p.1.2.2 wu e).mpr eu
  have cu := (m.2.2 bc iu).mp ((swap.2.2 eb ei).mp ee)
  have nu := (test _ _ both n h b c ⟨r,rx,rn⟩ eh ⟨e,eh,eb⟩ bc u eu).mpr cu
  have rw := (swap.2.2 rn wu).mpr nu
  have hw := (test _ _ inv r h e h rx eh eh eh w ew).mp rw
  have dv := (m.2.2 ld uv).mp ((swap.2.2 hl wu).mp hw)
  exact sym _ _ ((test _ _ swap j h l d xj eh hl ld v ev).mpr dv)

/-- Reproduction on the diagonal supplies the two cases of every
    unit reading. The zero case is tested only with the identity. -/
theorem directional_units (sym : ∀ x y, Q x y → Q y x) (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j := by
  intro e x ee
  obtain ⟨T,m|zero,test⟩ := read e x ee
  · have p := views_paired sym m
    exact .inr ⟨_,_,repeat_paired.mpr (sc_swap sym (repeat_paired.mp p)),
      directional_cross sym ee p (directional_expand sym m test)⟩
  refine .inl ?_
  intro a ea xa
  obtain ⟨i,_,j,_,ja⟩ := (test Q (views_self Q) a ea).mp xa
  exact zero j a ja

end

/-! ## RHDirectionalForward -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b d p q r t : X}

/-- Only the bare contact equation is used to cover a live row by
    a unit. Its own test on that direction cannot be silent. -/
theorem directional_reach (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (read : ∀ k x, Q k k → (∀ t, Contact.A Q k t → ¬ Q x t) ∨
      ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A k i → B x j → H i u → H u v → Q v j) (kt : Q k t) :
    ∃ e, Q e e ∧ ∃ H G, Contact.Paired Q H G ∧ H e k := by
  obtain ⟨e,f,i,ee,ek,fi,off⟩ := bare_cover bare kt
  have active : ¬ (∀ a, Contact.A Q e a → ¬ Q k a) :=
    bare_active bare ee fi off (k:=e) (fun quiet => quiet e (.inl am_refl) ee) ek kt
  obtain ⟨H,G,m,hit⟩ := (read e k ee).resolve_left active
  obtain ⟨u,eu⟩ := m.1.1 e
  obtain ⟨v,uv⟩ := m.1.1 u
  have vk := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e k u v rfl rfl eu uv
  have sq := repeat_paired.mpr (sc_join (repeat_paired.mp m) (repeat_paired.mp m))
  have raw : RawRead Q e e k k := ⟨ek,raw_self,.inr ⟨_,_,v,sq,⟨u,eu,uv⟩,vk⟩⟩
  exact ⟨e,ee,(axisread_image (bare_symmetric bare) ee raw).resolve_left (fun z => z t kt)⟩

/-- Transport a directional reading to every live row. Neither the
    local test nor a square equation on the family is supplied. -/
theorem directional_forward (h : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v) := by
  have sym := bare_symmetric h.1
  have read := directional_units sym h.2
  apply active_forward
  intro x k t
  constructor
  · intro kt
    obtain ⟨o,d,_,zero,l,_⟩ := (h.1 x k t).mp kt
    refine ⟨o,d,k,zero,l,active_rev l,sym _ _ kt,?_⟩
    obtain ⟨e,ee,_,_,p,ek'⟩ := directional_reach h.1 read kt
    obtain ⟨y,yx⟩ := p.2.1.2.1 x
    rcases read e y ee with miss|⟨H,G,m,hit⟩
    · left
      intro a ka
      obtain ⟨b,ba⟩ := p.1.2.1 a
      have ea := local_incidence ((p.1.2.2 ek' a).mpr (local_incidence ka))
      have eb := (p.1.2.2 ba e).mpr ea
      exact ⟨fun xa => (miss b eb (sym _ _ ((p.2.2 ba yx).mpr (sym _ _ xa)))).elim,
        fun oa => (zero a oa).elim⟩
    refine .inr ⟨H,G,m,?_⟩
    intro A B q i j u v ki xj iu vj
    have r := repeat_paired.mpr (sc_join (repeat_paired.mp p) (repeat_paired.mp q))
    exact (opposed_twice m).mpr
      (fun a b ia ab => hit _ _ r i j a b ⟨k,ek',ki⟩ ⟨x,yx,xj⟩ ia ab) u v iu vj
  rintro ⟨o,d,z,zero,l,r,tz,_⟩
  exact (h.1 x k t).mpr ⟨o,d,z,zero,l,r,tz⟩

end

/-! ## RHDirectionalReverse -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T H G A B : X → X → Prop}
variable {x y u v i j k z o e a b c d p q r s t : X}

/-- On a reproduced table, a common comparison on both sides
    of every test reads the point reached by applying it twice. -/
theorem directional_double (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v))
    (m : SameViews Q T) (eb : ∀ t, T e t ↔ Q b t) (by' : ∀ t, T b t ↔ Q y t)
    (s : SameViews Q S) (a : X) :
    ReadThrough Q T (ReadThrough Q S T) e a ↔ S y a := by
  have sym := (opposed_split old).1
  have comm := (views_commute_iff m s).mpr
    (fun _ _ _ _ => views_invariant (views_equivalent.mpr old) m s)
  exact (views_through (views_product sym s m) eb).trans
    ((comm b a).symm.trans (views_through s by'))

/-- Reading an ordinary contact back needs only the links. -/
theorem directional_bare (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z := by
  obtain ⟨sym,ret,_⟩ := opposed_split old
  have link := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  intro x k t
  apply (ret x k t).trans
  constructor
  · rintro ⟨o,d,z,zero,l,r,zt⟩
    exact ⟨o,d,z,zero,active_of_link l,active_of_link r,sym _ _ zt⟩
  rintro ⟨o,d,z,zero,l,r,tz⟩
  exact ⟨o,d,z,zero,(link _ _ _ _).mp l,(link _ _ _ _).mp r,sym _ _ tz⟩

theorem directional_back (old : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨sym,_,read⟩ := opposed_split old
  intro e x ee
  rcases read e x ee with quiet|⟨H,G,p,hit⟩
  · refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
    intro S s a ea
    have q := views_paired sym s
    obtain ⟨b,ba⟩ := q.2.1.2.1 a
    exact ⟨fun xa => (quiet b ((q.2.1.2.2 ba e).mpr ea) ((ba x).mpr xa)).elim,
      fun ⟨_,_,_,_,bad⟩ => bad.elim⟩
  have swap := repeat_paired.mpr (sc_swap sym (repeat_paired.mp p))
  obtain ⟨T,m,row,_⟩ := views_table sym swap
  obtain ⟨b,eb⟩ := p.2.1.1 e
  obtain ⟨y,by'⟩ := p.2.1.1 b
  obtain ⟨c,ec⟩ := p.1.1 e
  obtain ⟨d,cd⟩ := p.1.1 c
  have dx := hit Eq Eq (repeat_paired.mpr (sc_refl Q)) e x c d rfl rfl ec cd
  have dy := (p.2.2 cd by').mp ((p.2.2 ec eb).mp ee)
  have agree := (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ dx) (sym _ _ dy))
  refine ⟨T,.inl m,?_⟩
  intro S s a ea
  have q := views_paired sym s
  obtain ⟨j,ja⟩ := q.2.1.2.1 a
  have ej := (q.2.1.2.2 ja e).mpr ea
  have dj := local_incidence ((p.1.2.2 cd j).mp ((p.1.2.2 ec j).mp (local_incidence ej)))
  exact (ja x).symm.trans ((agree j dj).trans ((ja y).trans
    (directional_double old m (row e b eb) (row b y by') s a).symm))

theorem directional_iff :
    ((∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) ↔
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      PairLink Q x k d o ∧ PairLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ H G, Contact.Paired Q H G ∧
        ∀ A B, Contact.Paired Q A B → ∀ i j u v, A z i → B x j → H i u → G v j → Q u v)) :=
  ⟨directional_forward,fun old => ⟨directional_bare old,directional_back old⟩⟩

end

/-! ## RHDirectionalClosure -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y i j k z o e a d t : X}

/-- The previous local alternative and the whole commuting-square
    equality are now conclusions. -/
theorem directional_derived (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  obtain ⟨once,full⟩ := views_criterion.mpr (views_equivalent.mpr (directional_forward given.2))
  exact ⟨given.1,once,full given.1⟩

theorem directional_from_views (h : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  ⟨h.1,directional_iff.mpr (views_equivalent.mp (views_criterion.mp ⟨h.2.1,fun _ => h.2.2⟩))⟩

end

/-! ## RHOverlapColumn -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A : X → X → Prop}
variable {x y u v i j k z o e f a b d p q r s t : X}

/-- On a single direction two rows of admissible tables agree on
    every column if they share even one contact, wherever it lies. -/
theorem overlap_equal (sym : ∀ x y, Q x y → Q y x)
    (s : SameViews Q S) (r : SameViews Q R) (ex : Contact.A Q e x)
    (xa : S x a) (ea : R e a) : ∀ b, S x b ↔ R e b := by
  have p := views_paired sym s
  have q := views_paired sym r
  obtain ⟨i,xi⟩ := p.1.1 x
  obtain ⟨j,ej⟩ := q.1.1 e
  have ei := (p.1.2.2 xi e).mp ex
  have ij := (q.1.2.2 ej i).mp (local_incidence ei)
  have row := ge_touch (frame_direction.mp ij) ((xi a).mp xa) ((ej a).mp ea)
  exact fun b => (xi b).trans ((row b).trans (ej b).symm)

/-- An admissible table has a positive entry on the unit's direction. -/
theorem overlap_hit (sym : ∀ x y, Q x y → Q y x) (ee : Q e e) (r : SameViews Q R) :
    ∃ a, Contact.A Q e a ∧ R e a := by
  have p := views_paired sym r
  obtain ⟨a,ea⟩ := p.2.1.1 e
  exact ⟨a,(p.2.1.2.2 ea e).mp (.inl am_refl),(ea e).mp ee⟩

theorem overlap_full (sym : ∀ x y, Q x y → Q y x) (ex : Contact.A Q e x)
    (t : SameViews Q T) (all : ∀ S, SameViews Q S →
      ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (s : SameViews Q S) : ∀ b, S x b ↔ ReadThrough Q T (ReadThrough Q S T) e b := by
  obtain ⟨a,xa,ea⟩ := all S s
  exact overlap_equal sym s (views_product sym t (views_product sym s t)) ex xa ea

/-- The first comparison alone moves the reference to the given row
    in two applications, up to equality of complete rows. -/
theorem overlap_move (sym : ∀ x y, Q x y → Q y x) (ex : Contact.A Q e x)
    (t : SameViews Q T)
    (hit : ∃ a, Q x a ∧ ReadThrough Q T (ReadThrough Q Q T) e a) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨a,xa,ea⟩ := hit
  have u := views_product sym t (views_product sym (views_self Q) t)
  have row := overlap_equal sym (views_self Q) u ex xa ea
  exact ⟨_,_,views_paired sym u,fun b => (row b).symm⟩

/-- The original direction rule supplies overlap even without a
    decision about which points have contacts. -/
theorem overlap_back (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  have sym := bare_symmetric bare
  obtain ⟨T,t|zero,test⟩ := read e x ee
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,(test S s a ea).mpr hit,hit⟩
  left
  have quiet : ∀ b, Contact.A Q e b → ¬ Q x b := by
    intro b eb xb
    obtain ⟨_,_,j,_,jb⟩ := (test Q (views_self Q) b eb).mp xb
    exact zero j b jb
  intro a xa
  obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
  obtain ⟨U,u|blank,all⟩ := read E e EE
  · have v := views_product sym u (views_product sym (views_self Q) u)
    have hit := overlap_hit sym EE v
    obtain ⟨b,Eb,bhit⟩ := hit
    obtain ⟨_,_,p,move⟩ := overlap_move sym Ee u ⟨b,(all Q (views_self Q) b Eb).mpr bhit,bhit⟩
    have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
    exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
  obtain ⟨_,_,j,_,je⟩ := (all Q (views_self Q) e Ee).mp ee
  exact blank j e je

end

/-! ## RHOverlapSupport -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T H G A B : X → X → Prop}
variable {x y i k z o e f a b d p r s t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)

include axis in
theorem overlap_populated : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
  fun e x t ee ex xt => (axis e x ee ex).resolve_left (fun z => z t xt)

theorem overlap_reach (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (sym : ∀ x y, Q x y → Q y x)
    (ee : Q e e) (ex : Contact.A Q e x) (xt : Q x t) :
    ∃ H G, Contact.Paired Q H G ∧ H e x := by
  obtain ⟨_,m,all⟩ := axis e x t ee ex xt
  exact overlap_move sym ex m (all Q (views_self Q))

include axis in
theorem overlap_axis_decide (ee : Q e e) (ex : Contact.A Q e x) : Origin Q x ∨ ∃ t, Q x t := by
  rcases axis e x ee ex with z|⟨T,_,all⟩
  · exact .inl z
  obtain ⟨t,xt,_⟩ := all Q (views_self Q)
  exact .inr ⟨t,xt⟩

include bare axis in
theorem overlap_cover (xt : Q x t) :
    ∃ e, Q e e ∧ ∀ a, Contact.A Q e a ↔ Contact.A Q x a := by
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) ee ex xt
  exact ⟨e,ee,fun a => ⟨fun ea => local_incidence ((p.1.2.2 m a).mp (local_incidence ea)),
    fun xa => local_incidence ((p.1.2.2 m a).mpr (local_incidence xa))⟩⟩

variable (units : ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a)

include bare axis units in
/-- Only an incidence decision is required between two units.
    The comparison with any other live row follows by transport. -/
theorem overlap_support (xt : Q x t) (ki : Q k i) :
    (∀ a, Contact.A Q k a → ¬ Q x a) ∨ ∃ a, Contact.A Q k a ∧ Q x a := by
  obtain ⟨e,ee,dir⟩ := overlap_cover bare axis ki
  obtain ⟨g,_,_,gg,gx,_⟩ := bare_cover bare xt
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) gg gx xt
  rcases units e g ee gg with quiet|⟨a,ea,ga⟩
  · left
    intro b kb xb
    obtain ⟨a,ab⟩ := p.2.1.2.1 b
    exact quiet a ((p.2.1.2.2 ab e).mpr ((dir b).mpr kb)) ((p.2.2 m ab).mpr xb)
  obtain ⟨b,ab⟩ := p.2.1.1 a
  exact .inr ⟨b,(dir b).mp ((p.2.1.2.2 ab e).mp ea),(p.2.2 m ab).mp ga⟩

include bare axis units in
/-- The projection equation carries the decision from the target
    axis back to the original pair. No decision for an arbitrary
    row, or for the existence of a nonblank table, is needed. -/
theorem overlap_decide (ee : Q e e) (x : X) : Origin Q x ∨ ∃ t, Q x t := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x e e).mp ee
  let B := fun r s => Q s s → Origin Q r ∨ ∃ t, Q r t
  have same : B x e ↔ B d o := by
    apply link
    intro g gg f i fi off k r s a b active rs ga _ ra _
    refine ⟨fun _ _ => overlap_axis_decide axis gg ga,?_⟩
    intro _ ss
    rcases overlap_support bare axis units ss fi with quiet|⟨t,ft,st⟩
    · have go : Contact.Agree Q f o r := fun t ft =>
        ⟨fun ot => (zero t ot).elim,fun rt => (quiet t ft ((rs t ft).mp rt)).elim⟩
      have origin : Contact.A Q g o := .inr (fun ⟨t,_,ot⟩ => zero t ot)
      have row := bare_project bare gg fi off active go origin ga ra
      rcases overlap_axis_decide axis gg ga with z|⟨t,at'⟩
      · exact .inl (fun t rt => z t ((row t).mp rt))
      exact .inr ⟨t,(row t).mpr at'⟩
    exact .inr ⟨t,(rs t ft).mpr st⟩
  exact same.mpr (fun oo => (zero o oo).elim) ee

include bare axis units in
theorem overlap_support_all (ee : Q e e) (x : X) :
    (∀ a, Contact.A Q e a → ¬ Q x a) ∨ ∃ a, Contact.A Q e a ∧ Q x a := by
  rcases overlap_decide bare axis units ee x with z|⟨t,xt⟩
  · exact .inl (fun a _ => z a)
  exact overlap_support bare axis units xt ee

end

/-! ## RHOverlapExchange -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e a b c d p q r s t w : X}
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

end

/-! ## RHOverlapPolar -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A B : X → X → Prop}
variable {x y u v i k z o e f a b d p r t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare axis

/-- Two rows on a unit's direction can be compared constructively.
    A live row there lies in the paired orbit of the unit. -/
theorem overlap_axis_compare (ee : Q e e) (ex : Contact.A Q e x) (ey : Contact.A Q e y) :
    Contact.Row Q x y ∨ ¬ Contact.Row Q x y := by
  rcases overlap_axis_decide axis ee ex with z|⟨t,xt⟩
  · rcases overlap_axis_decide axis ee ey with o|⟨u,yu⟩
    · exact .inl (fun a => ⟨fun xa => (z a xa).elim,fun ya => (o a ya).elim⟩)
    exact .inr (fun h => z u ((h u).mpr yu))
  obtain ⟨_,_,p,m⟩ := overlap_reach (overlap_populated axis) (bare_symmetric bare) ee ex xt
  have xy := (p.1.2.2 m y).mp (local_incidence ey)
  rcases xy with row|apart
  · exact .inl row
  exact .inr (fun h => apart ⟨t,(h t).mp xt,xt⟩)

/-- Reaching a common reference by simultaneous projection transports
    the decision on the diagonal. One live endpoint suffices. -/
theorem overlap_compare (yt : Q y t) (x : X) :
    Contact.Row Q x y ∨ ¬ Contact.Row Q x y := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x y t).mp yt
  let B := fun a b => Origin Q b ∨ Contact.Row Q a b ∨ ¬ Contact.Row Q a b
  have r : B x y ↔ B d o := by
    apply link
    intro e ee f i fi off k u v a b active uv ea eb ua vb
    have possible := overlap_axis_compare bare axis ee ea eb
    have edge : ActiveLink Q u v a b :=
      fun _ good => good e ee f i fi off k u v a b active uv ea eb ua vb
    have same := projection_diagonal bare edge
    exact ⟨fun _ => .inr possible,fun _ => .inr
      (possible.imp same.mpr (fun no yes => no (same.mp yes)))⟩
  exact (r.mpr (.inl zero)).resolve_left (fun z => z t yt)

omit axis in
/-- Every self-contacting reference has a perpendicular unit. -/
theorem overlap_perpendicular (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (ee : Q e e) :
    ∃ f, Q f f ∧ (∀ a, Contact.A Q e a → ¬ Q f a) ∧
      (∀ a, Contact.A Q f a → ¬ Q e a) := by
  obtain ⟨E,F,i,EE,Ee,Fi,off⟩ := bare_cover bare ee
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) EE Ee ee
  obtain ⟨f,ff,_,left,right⟩ := bare_polar bare EE Fi off
  refine ⟨f,ff,fun a ea => left a
    (local_incidence ((p.1.2.2 m a).mpr (local_incidence ea))),?_⟩
  intro a fa ea
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact right b ((p.2.1.2.2 ba f).mpr fa) ((p.2.2 m ba).mpr ea)

omit axis in
/-- Without a decision about a blank row we can still characterize
    silence by the implication from a shared contact to equality. -/
theorem overlap_silence (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (ff : Q f f) (off : ∀ a, Contact.A Q e a → ¬ Q f a) (x : X) :
    (∀ t, Q f t → Q x t → Contact.Row Q x f) ↔ (∀ a, Contact.A Q e a → ¬ Q x a) := by
  constructor
  · intro same a ea xa
    have fx : Contact.A Q f x := .inr (fun ⟨t,ft,xt⟩ => off a ea ((same t ft xt a).mp xa))
    obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ff fx xa
    obtain ⟨b,ba⟩ := p.2.1.2.1 a
    exact off b ((p.2.1.2.2 ba e).mpr ea) ((p.2.2 m ba).mpr xa)
  exact fun quiet _ ft xt => bare_silent_meet bare ee quiet off xt ft

/-- The perpendicular unit describes exactly the silent rows,
    including blanks. Thus its direction is independent of its name. -/
theorem overlap_polar (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (x : X) :
    Contact.A Q f x ↔ (∀ a, Contact.A Q e a → ¬ Q x a) := by
  constructor
  · intro fx
    exact (overlap_silence bare (overlap_populated axis) ee ff off x).mp
      (fun _ ft xt => am_rev (ge_touch (frame_direction.mp fx) ft xt))
  intro quiet
  rcases overlap_compare bare axis ff x with row|ne
  · exact .inl row
  exact .inr (fun ⟨_,ft,xt⟩ => ne (bare_silent_meet bare ee quiet off xt ft))

end

/-! ## RHOverlapRead -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u i j k z o e f a b d p q s t : X}

/-- A live hit on this direction determines a row of the direction.
    All tests of the original point and that row agree there. -/
theorem overlap_represent (sym : ∀ x y, Q x y → Q y x)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (ea : Contact.A Q e a) (xa : Q x a) :
    ∃ y, Contact.A Q e y ∧ Q y a ∧
      ∀ S, SameViews Q S → ∀ b, Contact.A Q e b → (S x b ↔ S y b) := by
  obtain ⟨_,_,p,u⟩ := overlap_reach axis sym ee ea (sym _ _ xa)
  obtain ⟨y,ey⟩ := p.2.1.1 e
  have ya := sym _ _ ((p.2.2 u ey).mp ee)
  refine ⟨y,(p.2.1.2.2 ey e).mp (.inl am_refl),ya,?_⟩
  intro S s b eb
  have q := views_paired sym s
  obtain ⟨j,jb⟩ := q.2.1.2.1 b
  have ej := (q.2.1.2.2 jb e).mpr eb
  have aj := local_incidence ((p.1.2.2 u j).mp (local_incidence ej))
  have agree := (frame_directional sym).mpr (rb_shift_meet sym xa ya)
  exact (jb x).symm.trans ((agree j aj).trans (jb y))

/-- The column in the positive overlap may vary with the test.
    One table T works for the entire family. -/
theorem overlap_read (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (units : ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) := by
  have sym := bare_symmetric bare
  intro e x ee
  rcases overlap_support_all bare axis units ee x with quiet|⟨a,ea,xa⟩
  · refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
    intro S s b eb
    have q := views_paired sym s
    obtain ⟨j,jb⟩ := q.2.1.2.1 b
    exact ⟨fun xb => (quiet j ((q.2.1.2.2 jb e).mpr eb) ((jb x).mpr xb)).elim,
      fun ⟨_,_,_,_,bad⟩ => bad.elim⟩
  obtain ⟨y,ey,ya,all⟩ := overlap_represent sym (overlap_populated axis) ee ea xa
  obtain ⟨T,t,hit⟩ := (axis e y ee ey).resolve_left (fun z => z a ya)
  exact ⟨T,.inl t,fun S s b eb =>
    (all S s b eb).trans (overlap_full sym ey t hit s b)⟩

end

/-! ## RHOverlapEntry -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u v i j k z o e a b d p s t : X}

/-- A repeated evaluation transports the comparison through the
    square of T. This requires only the test on populated axis rows. -/
theorem overlap_square (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (t : SameViews Q T) (s : SameViews Q S) (e a : X) :
    ReadThrough Q T (ReadThrough Q S T) e a ↔ ReadThrough Q (ReadThrough Q T T) S e a := by
  have sym := bare_symmetric bare
  obtain ⟨i,ei⟩ := views_row (views_reverse t) e
  exact (views_through (views_product sym s t) ei).trans
    ((overlap_commute axis bare s t i a).trans
      ((views_through (views_product sym t s) ei).symm.trans
        (views_associate t t s sym e a).symm))

/-- One and the same initial contact makes T work for every comparison.
    Off the reference direction both the calibration and the requested
    reading must use columns of that direction. -/
theorem overlap_seed (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (t : SameViews Q T) (xb : Q x b) (hit : ReadThrough Q T T e b)
    (s : SameViews Q S) (whereAt : Contact.A Q e x ∨ (Contact.A Q e b ∧ Contact.A Q e a)) :
    S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  have u := views_product sym t t
  have p := views_paired sym u
  obtain ⟨y,ey⟩ := p.1.1 e
  have along := (p.1.2.2 ey e).mp (.inl am_refl)
  have yb := (ey b).mp hit
  refine Iff.trans ?_ ((views_through s ey).symm.trans (overlap_square bare axis t s e a).symm)
  rcases whereAt with ex|⟨eb,ea⟩
  · have row := overlap_equal sym (views_self Q) u ex xb hit
    exact views_equal s (x:=x) (y:=y) (fun j => (row j).trans (ey j)) a
  obtain ⟨z,ez,zb,matchAll⟩ := overlap_represent sym axis ee eb xb
  have yz := (p.1.2.2 ey z).mp (local_incidence ez)
  have row := ge_touch (frame_direction.mp yz) zb yb
  exact (matchAll S s a ea).trans (views_equal s row a)

/-- No intermediate table is prescribed. A positive entry alone
    supplies a repeatable table. In particular this also handles an
    input with no known decision procedure for having a contact. -/
theorem overlap_entry (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  intro e x ee ex S s a
  constructor
  · intro xa
    obtain ⟨b,ba⟩ := (views_paired sym s).2.1.2.1 a
    have xb := (ba x).mpr xa
    obtain ⟨T,t,all⟩ := axis e x b ee ex xb
    have u := overlap_full sym ex t all (views_self Q) b
    have hit := (views_right_unit (views_product sym t t) e b).mp
      ((overlap_square bare axis t (views_self Q) e b).mp (u.mp xb))
    exact ⟨T,b,t,xb,hit,(overlap_full sym ex t all s a).mp xa⟩
  rintro ⟨T,b,t,xb,hit,v⟩
  exact (overlap_seed bare axis ee t xb hit s (.inl ex)).mpr v

/-- Recover a uniform witness from the entry equation at a single
    known contact of Q. The column witnessing overlap may vary. -/
theorem overlap_uniform_of_entry (sym : ∀ x y, Q x y → Q y x)
    (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x t ee ex xt
  obtain ⟨T,b,m,xb,hit,_⟩ := (ret e x ee ex Q (views_self Q) t).mp xt
  refine ⟨T,m,?_⟩
  intro S s
  obtain ⟨a,_,ea⟩ := overlap_hit sym ee (views_product sym m (views_product sym s m))
  exact ⟨a,(ret e x ee ex S s a).mpr ⟨T,b,m,xb,hit,ea⟩,ea⟩

/-- Exact return of all entries along the observed direction, even
    at an arbitrary input whose row is not known to be populated. -/
theorem overlap_propagate (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (s : SameViews Q S) (ea : Contact.A Q e a) :
    S x a ↔ ∃ T b, SameViews Q T ∧ Contact.A Q e b ∧ Q x b ∧
      ReadThrough Q T T e b ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  constructor
  · intro xa
    have p := views_paired sym s
    obtain ⟨b,ba⟩ := p.2.1.2.1 a
    have xb := (ba x).mpr xa
    have eb := (p.2.1.2.2 ba e).mpr ea
    obtain ⟨y,ey,yb,all⟩ := overlap_represent sym axis ee eb xb
    obtain ⟨T,t,test⟩ := axis e y b ee ey yb
    have positive := (overlap_full sym ey t test (views_self Q) b).mp yb
    have hit := (views_right_unit (views_product sym t t) e b).mp
      ((overlap_square bare axis t (views_self Q) e b).mp positive)
    exact ⟨T,b,t,eb,xb,hit,(overlap_full sym ey t test s a).mp ((all S s a ea).mp xa)⟩
  rintro ⟨T,b,t,eb,xb,hit,result⟩
  exact (overlap_seed bare axis ee t xb hit s (.inr ⟨eb,ea⟩)).mpr result

end

/-! ## RHOverlapLocal -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y u i j k z o e f a b d p s t : X}

/-- A positive overlap for two units is only used at the original table. -/
theorem overlap_unit_test (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e f, Q e e → Q f f →
      (∀ a, Contact.A Q e a → ¬ Q f a) ∨ ∃ a, Contact.A Q e a ∧ Q f a := by
  intro e f ee ff
  rcases test e f ee (.inr ff) with quiet|⟨_,_,all⟩
  · exact .inl quiet
  obtain ⟨a,ea,fa,_⟩ := all Q (views_self Q)
  exact .inr ⟨a,ea,fa⟩

/-- On an axis the silent alternative means that the point is blank.
    We prove this before recovering the directional evaluation. -/
theorem overlap_axis_test (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  rcases test e x ee (.inl ex) with quiet|⟨T,t,all⟩
  · left
    intro a xa
    obtain ⟨E,f,i,EE,Ee,fi,off⟩ := bare_cover bare ee
    have live := (test E e EE (.inl Ee)).resolve_left (fun no => no e Ee ee)
    obtain ⟨U,u,each⟩ := live
    obtain ⟨b,_,eb,hit⟩ := each Q (views_self Q)
    obtain ⟨_,_,p,move⟩ := overlap_move (bare_symmetric bare) Ee u ⟨b,eb,hit⟩
    have Ex := local_incidence ((p.1.2.2 move x).mpr (local_incidence ex))
    exact bare_active bare EE fi off (k:=e) (fun h => h e Ee ee) Ex xa quiet
  refine .inr ⟨T,t,?_⟩
  intro S s
  obtain ⟨a,_,xa,hit⟩ := all S s
  exact ⟨a,xa,hit⟩

/-- Agreement everywhere follows from one shared contact for each
    test on the direction or between units. No selected graph is used. -/
theorem overlap_expand (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
    (test : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :
    ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a) :=
  overlap_read bare (overlap_axis_test bare test) (overlap_unit_test test)

theorem overlap_restrict (sym : ∀ x y, Q x y → Q y x)
    (read : ∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :
    ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee _
  obtain ⟨T,t|zero,all⟩ := read e x ee
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,hit⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,ea,(all S s a ea).mpr hit,hit⟩
  left
  intro a ea xa
  obtain ⟨_,_,j,_,ja⟩ := (all Q (views_self Q) a ea).mp xa
  exact zero j a ja

theorem overlap_forward (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) :=
  ⟨given.1,given.2.1,overlap_expand given.2.1 given.2.2⟩

theorem overlap_reverse (prior : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a))) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) :=
  ⟨prior.1,prior.2.1,overlap_restrict (bare_symmetric prior.2.1) prior.2.2⟩

end

/-! ## RHOverlapDecision -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x i j k z o e a b d q s t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- At a given point the old single-table witness exists exactly
    when the presence of a directional contact can be resolved. -/
theorem overlap_decision (ee : Q e e) (x : X) :
    (∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) ↔
    (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a := by
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨T,t|empty,all⟩
    · obtain ⟨a,ea,answer⟩ := overlap_hit sym ee (views_product sym t (views_product sym (views_self Q) t))
      exact .inl ⟨a,ea,(all Q (views_self Q) a ea).mpr answer⟩
    refine .inr ?_
    rintro ⟨a,ea,xa⟩
    obtain ⟨_,_,i,_,ia⟩ := (all Q (views_self Q) a ea).mp xa
    exact empty i a ia
  rintro (⟨a,ea,xa⟩|silent)
  · obtain ⟨T,b,t,eb,xb,hit,_⟩ := (overlap_propagate bare ret ee (views_self Q) ea).mp xa
    have live := overlap_uniform_of_entry sym ret
    exact ⟨T,.inl t,fun _ s _ ed => overlap_seed bare live ee t xb hit s (.inr ⟨eb,ed⟩)⟩
  refine ⟨fun _ _ => False,.inr (fun _ _ h => h),?_⟩
  intro S s b eb
  have q := views_paired sym s
  obtain ⟨j,jb⟩ := q.2.1.2.1 b
  exact ⟨fun xb => (silent ⟨j,(q.2.1.2.2 jb e).mpr eb,(jb x).mpr xb⟩).elim,
    fun ⟨_,_,_,_,bad⟩ => bad.elim⟩

/-- The exact remaining informational requirement only concerns
    comparisons on an axis and comparisons between units. -/
theorem overlap_upgrade (resolve : ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) :
    ∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  have sym := bare_symmetric bare
  intro e x ee eligible
  obtain ⟨T,t|zero,all⟩ := (overlap_decision bare ret ee x).mpr (resolve e x ee eligible)
  · refine .inr ⟨T,t,?_⟩
    intro S s
    obtain ⟨a,ea,answer⟩ := overlap_hit sym ee (views_product sym t (views_product sym s t))
    exact ⟨a,ea,(all S s a ea).mpr answer,answer⟩
  left
  intro a ea xa
  obtain ⟨_,_,j,_,ja⟩ := (all Q (views_self Q) a ea).mp xa
  exact zero j a ja

omit ret in
/-- No selection or solution is used on either side. -/
theorem overlap_boundary :
    (∀ e x, Q e e → ∃ T, (SameViews Q T ∨ ∀ i j, ¬ T i j) ∧
      ∀ S, SameViews Q S → ∀ a, Contact.A Q e a →
        (S x a ↔ ReadThrough Q T (ReadThrough Q S T) e a)) ↔
    (∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a) := by
  constructor
  · intro read
    have point := overlap_entry bare (overlap_populated (overlap_back bare read))
    exact ⟨point,fun e x ee _ => (overlap_decision bare point ee x).mp (read e x ee)⟩
  rintro ⟨h,d⟩
  exact overlap_expand bare (overlap_upgrade bare h d)

end

/-! ## RHPencilAgreement -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y u v i j k z o e f a b c d p r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- Two points agreeing in a direction silent on the projecting axis
    and in a unit direction active there cannot have distinct rows.
    Only positive entry return is used. -/
theorem pencil_not_distinct (ee : Q e e) (fi : Q f i)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a) (jj : Q j j)
    (active : ¬ (∀ a, Contact.A Q e a → ¬ Q j a))
    (fr : Contact.Agree Q f r s) (jr : Contact.Agree Q j r s) :
    ¬ ¬ Contact.Row Q r s := by
  intro distinct
  have impossible {w : X} (ew : Contact.A Q e w) (rw : Contact.Agree Q j r w) : False := by
    have edge : ActiveLink Q r s w w :=
      fun _ good => good e ee f i fi off j r s w w active fr ew ew rw
        (fun t jt => (jr t jt).symm.trans (rw t jt))
    exact distinct ((projection_diagonal bare edge).mpr (fun _ => Iff.rfl))
  have detected : ¬ (∀ b, Contact.A Q j b → ¬ Q r b) := by
    intro silent
    obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact impossible (w:=o) (.inr (fun ⟨b,_,ob⟩ => zero b ob))
      (fun b jb => ⟨fun rb => (silent b jb rb).elim,fun ob => (zero b ob).elim⟩)
  have sym := bare_symmetric bare
  apply active
  intro a ea ja
  apply detected
  intro t jt rt
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym jj jt (sym _ _ rt)
  obtain ⟨w,aw⟩ := p.2.1.1 a
  have ew := (p.2.1.2.2 aw e).mp ea
  have wt := sym _ _ ((p.2.2 m aw).mp ja)
  exact impossible ew (fun b jb => bare_meeting_reading bare rt wt b
    (local_incidence ((p.1.2.2 m b).mp (local_incidence jb))))

/-- If a unit does not read the axis, no row on that axis
    can have a contact anywhere in the unit's direction. -/
theorem pencil_miss (ff : Q f f) (silent : ∀ c, Contact.A Q e c → ¬ Q f c)
    (ea : Contact.A Q e a) (ft : Contact.A Q f t) : ¬ Q a t := by
  intro hit
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff ft (sym _ _ hit)
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact silent b ((p.2.1.2.2 ba e).mpr ea) ((p.2.2 m ba).mpr (sym _ _ hit))

/-- Every link preserves the double negation of directional agreement.
    The projection argument needs no classification of any row. -/
theorem pencil_weak (ff : Q f f) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y → ¬ ¬ Contact.Agree Q f u v := by
  have same : (¬ ¬ Contact.Agree Q f x y) ↔ (¬ ¬ Contact.Agree Q f u v) := by
    apply link (fun r s => ¬ ¬ Contact.Agree Q f r s)
    intro e ee j i ji off k r s a b active jr ea eb ra sb
    have edge : ActiveLink Q r s a b :=
      fun _ good => good e ee j i ji off k r s a b active jr ea eb ra sb
    have eq := projection_diagonal bare edge
    constructor
    · intro nn no
      apply nn
      intro fr
      have rs : ¬ Contact.Row Q r s := fun row => no (fun t _ => eq.mp row t)
      have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
        fun c ec fc => pencil_not_distinct bare live ee ji off ff
          (fun h => h c ec fc) jr fr rs
      exact no (fun t ft =>
        ⟨fun ha => (pencil_miss bare live ff silent ea ft ha).elim,
         fun hb => (pencil_miss bare live ff silent eb ft hb).elim⟩)
    intro nn no
    apply nn
    intro ab
    have ne : ¬ Contact.Row Q a b := fun row => no (fun t _ => eq.mpr row t)
    have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
      fun c ec fc => ne (bare_separate bare ee ji off (k:=f) (fun h => h c ec fc) ea eb ab)
    have align : ¬ Contact.A Q f j := by
      intro fj
      obtain ⟨_,_,p,h⟩ := overlap_reach live (bare_symmetric bare) ff fj ji
      exact no (fun t ft => jr t (local_incidence ((p.1.2.2 h t).mp (local_incidence ft))))
    exact align (.inr (fun ⟨_,ft,jt⟩ =>
      align (.inl (bare_silent_meet bare ee off silent jt ft))))
  exact fun h => same.mp (fun no => no h)

end

/-! ## RHPencilCommon -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A B : X → X → Prop}
variable {x y v i j k z o e f a b c d r s t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live

/-- The unit covering a row with a contact has exactly its direction. -/
theorem pencil_cover (xt : Q x t) :
    ∃ g, Q g g ∧ ∀ a, Contact.A Q g a ↔ Contact.A Q x a := by
  obtain ⟨g,_,_,gg,gx,_⟩ := bare_cover bare xt
  obtain ⟨_,_,m,step⟩ := overlap_reach live (bare_symmetric bare) gg gx xt
  exact ⟨g,gg,fun a => ⟨fun ga => local_incidence ((m.1.2.2 step a).mp
    (local_incidence ga)),fun xa => local_incidence ((m.1.2.2 step a).mpr
    (local_incidence xa))⟩⟩

/-- Points on the target axis are silent in the transverse direction. -/
theorem pencil_quiet (ee : Q e e) (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (ex : Contact.A Q e x) : ∀ a, Contact.A Q f a → ¬ Q x a := by
  intro a fa xa
  obtain ⟨_,_,m,step⟩ := overlap_reach live (bare_symmetric bare) ee ex xa
  obtain ⟨b,ba⟩ := m.2.1.2.1 a
  exact back b ((m.2.1.2.2 ba f).mpr fa) ((m.2.2 step ba).mpr xa)

/-- A direction of agreement exists when one point has a contact. -/
theorem pencil_common (x y t : X) (yt : Q y t) :
    ∃ k, Q k k ∧ Contact.Agree Q k x y := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x y t).mp yt
  let B := fun r s => Origin Q s ∨ ∃ k, Q k k ∧ Contact.Agree Q k r s
  have eq : B x y ↔ B d o := by
    apply link
    intro g gg f i fi _ _ r s a b _ rs ga gb _ _
    constructor
    · intro _
      obtain ⟨v,vv,_,back⟩ := overlap_perpendicular bare live gg
      exact .inr ⟨v,vv,fun c vc =>
        ⟨fun ac => (pencil_quiet bare live gg back ga c vc ac).elim,
         fun bc => (pencil_quiet bare live gg back gb c vc bc).elim⟩⟩
    intro _
    obtain ⟨j,jj,dir⟩ := pencil_cover bare live fi
    exact .inr ⟨j,jj,fun c jc => rs c ((dir c).mp jc)⟩
  exact (eq.mpr (.inl zero)).resolve_left (fun z => z t yt)

/-- Silence in any direction missed by a given unit has the same
    meaning. The shared-contact implication is independent of the axis. -/
theorem pencil_transfer (ee : Q e e) (ff : Q f f) (kk : Q k k)
    (ef : ∀ a, Contact.A Q f a → ¬ Q e a)
    (ek : ∀ a, Contact.A Q k a → ¬ Q e a)
    (xk : ∀ a, Contact.A Q k a → ¬ Q x a) :
    ∀ a, Contact.A Q f a → ¬ Q x a :=
  (overlap_silence bare live ff ee ef x).mp ((overlap_silence bare live kk ee ek x).mpr xk)

/-- Check just one row e at the direction of agreement of x and e.
    Either this gives a contact of x, or x misses the polar of e. -/
theorem pencil_detect (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a) (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
    (x : X) : (∀ a, Contact.A Q f a → ¬ Q x a) ∨ ∃ t, Q x t := by
  obtain ⟨k,kk,agree⟩ := pencil_common bare live x e e ee
  rcases test k kk with silent|⟨a,ka,ea⟩
  · exact .inl (pencil_transfer bare live ee ff kk back silent
      (fun a ka xa => silent a ka ((agree a ka).mp xa)))
  exact .inr ⟨a,(agree a ka).mpr ea⟩

/-- Two perpendicular reference rows detect every nonempty row. -/
theorem pencil_support (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (left : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
    (right : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q f a) ∨ ∃ a, Contact.A Q k a ∧ Q f a)
    (x : X) : Origin Q x ∨ ∃ t, Q x t := by
  rcases pencil_detect bare live ee ff back left x with xf|hit
  · rcases pencil_detect bare live ff ee off right x with xe|hit
    · exact .inl (bare_transverse_blank bare ee ff off xe xf)
    exact .inr hit
  exact .inr hit

end

/-! ## RHPencilInterpolate -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A B : X → X → Prop}
variable {x y u v j k z o e f a b c d p r t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
variable (common : ∀ x y t, Q y t → ∃ k, Q k k ∧ Contact.Agree Q k x y)
variable (carry : ∀ k x y u v, Q k k → ActiveLink Q x y u v →
      Contact.Agree Q k x y → ¬ ¬ Contact.Agree Q k u v)
include bare live

/-- A populated row on the reference direction sees exactly the
    directions seen by the reference. -/
theorem pencil_move_hit (ee : Q e e) (ex : Contact.A Q e x) (xt : Q x t)
    (ka : Contact.A Q k a) (ea : Q e a) :
    ∃ b, Contact.A Q k b ∧ Q x b := by
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ex xt
  obtain ⟨b,ab⟩ := p.2.1.1 a
  exact ⟨b,(p.2.1.2.2 ab k).mp ka,(p.2.2 m ab).mp ea⟩

/-- Interchange the two directions of a positive comparison. -/
theorem pencil_reciprocal (kk : Q k k) (ka : Contact.A Q k a) (ea : Q e a) :
    ∃ b, Contact.A Q e b ∧ Q k b := by
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ka (sym e a ea)
  obtain ⟨b,be⟩ := p.2.1.2.1 e
  exact ⟨b,(p.2.1.2.2 be e).mpr (.inl am_refl),(p.2.2 m be).mpr (sym e a ea)⟩

/-- A positive entry at a column on the direction fixes the entire
    reading on that direction. -/
theorem pencil_agree_hit (kk : Q k k) (ka : Contact.A Q k a) (xa : Q x a)
    (ya : Q y a) : Contact.Agree Q k x y := by
  have sym := bare_symmetric bare
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ka (sym x a xa)
  exact fun b kb => bare_meeting_reading bare xa ya b
    (local_incidence ((p.1.2.2 m b).mp (local_incidence kb)))

include common in
/-- Interpolate two prescribed columns. One is live on the fixed
    axis and the other has a contact on its perpendicular. -/
theorem pencil_common_contact (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q e a) ∨
      ∃ a, Contact.A Q k a ∧ Q e a)
    (ey : Contact.A Q e y) (yu : Q y u) (ft : Contact.A Q f t) (zt : Q z t) :
    ∃ a, Q y a ∧ Q z a := by
  obtain ⟨g,gg,agree⟩ := common z y u yu
  rcases test g gg with quiet|⟨a,ga,ea⟩
  · have silent : ∀ b, Contact.A Q g b → ¬ Q z b := by
      intro b gb zb
      obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ey yu
      obtain ⟨c,cb⟩ := p.2.1.2.1 b
      exact quiet c ((p.2.1.2.2 cb g).mpr gb)
        ((p.2.2 m cb).mpr ((agree b gb).mp zb))
    have along := (overlap_silence bare live gg ee quiet z).mpr silent
    exact ((overlap_silence bare live ff ee back z).mp along t ft zt).elim
  obtain ⟨b,gb,yb⟩ := pencil_move_hit bare live ee ey yu ga ea
  exact ⟨b,yb,(agree b gb).mpr yb⟩

variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

omit bare in
/-- The classification of a row suffices for the live-axis premise
    in the polarity and coverage arguments. -/
theorem pencil_axis_status (ee : Q e e) (ex : Contact.A Q e x) :
    Origin Q x ∨ ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  rcases total x with blank|⟨t,xt⟩
  · exact .inl blank
  exact .inr (live e x t ee ex xt)

/-- Testing the reference against all units also settles the
    reading of every point against this one reference. -/
theorem pencil_fixed_read (ff : Q f f)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (x : X) :
    (∀ a, Contact.A Q f a → ¬ Q x a) ∨ ∃ a, Contact.A Q f a ∧ Q x a := by
  rcases total x with zero|⟨t,xt⟩
  · exact .inl (fun a _ => zero a)
  obtain ⟨k,kk,dir⟩ := overlap_cover bare
    (fun _ _ => pencil_axis_status live total) xt
  rcases test k kk with silent|⟨b,kb,fb⟩
  · left
    intro a fa xa
    obtain ⟨b,xb,fb⟩ := pencil_reciprocal bare live ff fa xa
    exact silent b ((dir b).mpr xb) fb
  obtain ⟨a,fa,ka⟩ := pencil_reciprocal bare live kk kb fb
  exact .inr (pencil_move_hit bare live kk ((dir x).mpr (.inl am_refl)) xt fa ka)

/-- If the first reference sees k, the perpendicular to k sees the
    second reference. Match any prescribed transverse column there. -/
theorem pencil_perpendicular_row (ee : Q e e) (ff : Q f f)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (test : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (kk : Q k k) (ka : Contact.A Q k a) (ea : Q e a)
    (fv : Contact.A Q f v) (vx : Q v x) :
    ∃ p, Q p v ∧ ∀ t, Contact.A Q k t → ¬ Q p t := by
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
    fun _ _ => pencil_axis_status live total
  obtain ⟨j,jj,away,_⟩ := overlap_perpendicular bare live kk
  rcases test j jj with silent|⟨b,jb,fb⟩
  · have ej : Contact.A Q e j := by
      apply (overlap_polar bare axis ff ee back j).mpr
      intro c fc jc
      obtain ⟨b,jb,fb⟩ := pencil_reciprocal bare live ff fc jc
      exact silent b jb fb
    obtain ⟨b,kb,jb⟩ := pencil_move_hit bare live ee ej jj ka ea
    exact (away b kb jb).elim
  obtain ⟨p,jp,vp⟩ := pencil_move_hit bare live ff fv vx jb fb
  exact ⟨p,bare_symmetric bare v p vp,(overlap_polar bare axis kk jj away p).mp jp⟩

include common carry

/-- Two unit rows suffice. Subtract a perpendicular row having the
    required transverse contact. Interpolate the transverse contact
    and the reading of the difference, then cancel the subtraction. -/
theorem pencil_interpolate (ee : Q e e) (ff : Q f f)
    (off : ∀ a, Contact.A Q e a → ¬ Q f a)
    (back : ∀ a, Contact.A Q f a → ¬ Q e a)
    (left : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q e a) ∨
      ∃ a, Contact.A Q k a ∧ Q e a)
    (right : ∀ k, Q k k → (∀ a, Contact.A Q k a → ¬ Q f a) ∨
      ∃ a, Contact.A Q k a ∧ Q f a)
    (kk : Q k k) (x : X) :
    (∀ t, Contact.A Q k t → ¬ Q x t) ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  have sym := bare_symmetric bare
  have axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a :=
    fun _ _ => pencil_axis_status live total
  have side := pencil_fixed_read bare live total ff right x
  rcases left k kk with silent|⟨a,ka,ea⟩
  · have fk : Contact.A Q f k := by
      apply (overlap_polar bare axis ee ff off k).mpr
      intro c ec kc
      obtain ⟨b,kb,eb⟩ := pencil_reciprocal bare live ee ec kc
      exact silent b kb eb
    obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff fk kk
    rcases side with quiet|⟨b,fb,xb⟩
    · exact .inl (fun b kb => quiet b
        (local_incidence ((p.1.2.2 m b).mpr (local_incidence kb))))
    exact .inr ⟨b,local_incidence ((p.1.2.2 m b).mp (local_incidence fb)),xb⟩
  rcases side with quiet|⟨v,fv,xv⟩
  · rcases total x with zero|⟨t,xt⟩
    · exact .inl (fun t _ => zero t)
    have ex := (overlap_polar bare axis ff ee back x).mpr quiet
    exact .inr (pencil_move_hit bare live ee ex xt ka ea)
  obtain ⟨p,pv,quiet⟩ := pencil_perpendicular_row bare live total ee ff back right
    kk ka ea fv (sym x v xv)
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x p v).mp pv
  have same := pencil_agree_hit bare live ff fv xv pv
  have ed : Contact.A Q e d := by
    apply (overlap_polar bare axis ff ee back d).mpr
    intro b fb db
    exact carry f x p d o ff link same (fun h => zero b ((h b fb).mp db))
  rcases total d with blank|⟨t,dt⟩
  · have row := (projection_zero bare zero link).mp blank
    exact .inl (fun b kb xb => quiet b kb ((row b).mp xb))
  obtain ⟨z,kz,dz⟩ := pencil_move_hit bare live ee ed dt ka ea
  obtain ⟨b,eb,kb⟩ := pencil_reciprocal bare live kk ka ea
  obtain ⟨c,ec,zc⟩ := pencil_move_hit bare live kk kz (sym d z dz) eb kb
  obtain ⟨r,vr,zr⟩ := pencil_common_contact bare live common ff ee off right
    fv (sym x v xv) ec zc
  have other : ActiveLink Q r p d o := by
    intro B good
    exact good e ee f f ff off k r p d o (fun silent => silent b eb kb)
      (pencil_agree_hit bare live ff fv (sym v r vr) pv) ed
      (.inr (fun ⟨b,_,ob⟩ => zero b ob))
      (pencil_agree_hit bare live kk kz (sym z r zr) dz)
      (fun b kb => ⟨fun pb => (quiet b kb pb).elim,fun ob => (zero b ob).elim⟩)
  have row := projection_unique bare (active_rev link) (active_rev other)
  exact .inr ⟨z,kz,(row z).mpr (sym z r zr)⟩

end

/-! ## RHPencilOne -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q S T A : X → X → Prop}
variable {x y v k z o e f a b d p r t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (ee : Q e e) (ff : Q f f)
variable (off : ∀ a, Contact.A Q e a → ¬ Q f a)
variable (back : ∀ a, Contact.A Q f a → ¬ Q e a)
variable (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a)
include ee ff off back test

/-- On the silent side of the observed direction we can already
    classify rows. The polar itself has no test supplied. -/
theorem pencil_side (quiet : ∀ a, Contact.A Q e a → ¬ Q x a) :
    Origin Q x ∨ ∃ t, Q x t := by
  rcases pencil_detect bare live ee ff back test x with left|hit
  · exact .inl (bare_transverse_blank bare ee ff off quiet left)
  exact .inr hit

/-- A difference of rows agreeing along e is silent there.
    Transport only under double negation suffices against a contact. -/
theorem pencil_difference (zero : Origin Q o)
    (link : ActiveLink Q x y d o) (agree : Contact.Agree Q e x y) :
    Origin Q d ∨ ∃ t, Q d t := by
  apply pencil_side bare live ee ff off back test
  intro t et dt
  exact pencil_weak bare live ee link agree (fun h => zero t ((h t et).mp dt))

/-- To recognize the polar direction, subtract the polar itself.
    A nonzero difference rules out a common contact by cancellation. -/
theorem pencil_polar_axis (quiet : ∀ a, Contact.A Q e a → ¬ Q x a) :
    Contact.A Q f x := by
  obtain ⟨o,d,_,zero,link,_⟩ := (bare x f f).mp ff
  have same : Contact.Agree Q e x f := fun a ea =>
    ⟨fun xa => (quiet a ea xa).elim,fun fa => (off a ea fa).elim⟩
  rcases pencil_difference bare live ee ff off back test zero link same with blank|⟨t,dt⟩
  · exact .inl ((projection_zero bare zero link).mp blank)
  exact .inr (fun ⟨_,fa,xa⟩ => (projection_zero bare zero link).mpr
    (bare_silent_meet bare ee quiet off xa fa) t dt)

/-- On a column z where e has a contact, z minus e is perpendicular
    to e. If it is live we reconstruct z from its two readings, using
    an intersection with the original column e. -/
theorem pencil_cross (ez : Q e z) (ne : ¬ Contact.Row Q z e) :
    ∃ v, Contact.A Q f v ∧ Q z v := by
  have sym := bare_symmetric bare
  obtain ⟨o,d,_,zero,link,_⟩ := (bare z e e).mp ee
  have same := bare_meeting_reading bare (sym _ _ ez) ee
  have quiet : ∀ a, Contact.A Q e a → ¬ Q d a :=
    fun a ea da => pencil_weak bare live ee link same (fun h => zero a ((h a ea).mp da))
  have fd := pencil_polar_axis bare live ee ff off back test quiet
  obtain ⟨t,dt⟩ := (pencil_side bare live ee ff off back test quiet).resolve_left
    (fun zd => ne ((projection_zero bare zero link).mp zd))
  obtain ⟨v,fv,dv⟩ := pencil_move_hit bare live ff fd dt (.inl am_refl) ff
  obtain ⟨w,ew,vw⟩ := pencil_common_contact bare live (pencil_common bare live)
    ee ff back test (.inl am_refl) ee fd (sym _ _ dv)
  have other : ActiveLink Q w e d o := fun _ good =>
    good f ff e e ee back f w e d o (fun no => no f (.inl am_refl) ff)
      (bare_meeting_reading bare (sym _ _ ew) ee) fd
      (.inr (fun ⟨a,_,oa⟩ => zero a oa))
      (pencil_agree_hit bare live ff fv (sym _ _ vw) dv)
      (fun a fa => ⟨fun ea => (back a fa ea).elim,fun oa => (zero a oa).elim⟩)
  have row := projection_unique bare (active_rev link) (active_rev other)
  exact ⟨v,fv,(row v).mpr (sym _ _ vw)⟩

/-- The polar row has a decision at every unit without being tested.
    When e sees k, compare the witnessing column to e by subtraction. -/
theorem pencil_second : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q f a) ∨ ∃ a, Contact.A Q k a ∧ Q f a := by
  have sym := bare_symmetric bare
  intro k kk
  rcases test k kk with silent|⟨z,kz,ez⟩
  · have fk := pencil_polar_axis bare live ee ff off back test (x:=k)
      (fun a ea ka => by
        obtain ⟨b,kb,eb⟩ := pencil_reciprocal bare live ee ea ka
        exact silent b kb eb)
    exact .inr ⟨f,local_incidence fk,ff⟩
  obtain ⟨o,d,_,zero,link,_⟩ := (bare z e e).mp ee
  rcases pencil_difference bare live ee ff off back test zero link
    (bare_meeting_reading bare (sym _ _ ez) ee) with blank|⟨t,dt⟩
  · have ke := views_replace kz ((projection_zero bare zero link).mp blank)
    obtain ⟨_,_,p,m⟩ := overlap_reach live sym kk ke ee
    exact .inl (fun a ka => off a (local_incidence ((p.1.2.2 m a).mp (local_incidence ka))))
  obtain ⟨v,fv,zv⟩ := pencil_cross bare live ee ff off back test ez
    (fun r => (projection_zero bare zero link).mpr r t dt)
  obtain ⟨_,_,p,m⟩ := overlap_reach live sym ff fv (sym _ _ zv)
  obtain ⟨a,az⟩ := p.2.1.2.1 z
  exact .inr ⟨a,(p.2.1.2.2 az k).mpr kz,(p.2.2 m az).mpr (sym _ _ zv)⟩

omit ff off back in
/-- From one fixed row tested against units to every row tested
    against every unit. The second reference is obtained internally. -/
theorem pencil_all (kk : Q k k) (x : X) :
    (∀ t, Contact.A Q k t → ¬ Q x t) ∨ ∃ t, Contact.A Q k t ∧ Q x t := by
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  have second := pencil_second bare live ee ff off back test
  have total := pencil_support bare live ee ff off back test second
  exact pencil_interpolate bare live (pencil_common bare live)
    (fun _ _ _ _ _ h => pencil_weak bare live h) total ee ff off back test second kk x

end

/-! ## RHPencilPin -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S H G A B : X → X → Prop}
variable {e x y i j u v t : X}

/-- A shared column carries agreement of the two images from one
    endpoint to the other by comparing the two images of the column. -/
theorem pencil_bridge (sym : ∀ x y, Q x y → Q y x)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ei : H e i) (ej : A e j) (ij : Contact.Row Q i j)
    (xu : H x u) (xv : A x v) (et : Q e t) (xt : Q x t) :
    Contact.Row Q u v := by
  obtain ⟨a,ta⟩ := p.2.1.1 t
  obtain ⟨b,tb⟩ := q.2.1.1 t
  have ab := (q.2.1.2.2 tb a).mp
    (local_incidence ((p.2.1.2.2 ta t).mp (.inl am_refl)))
  have same := ge_touch (frame_direction.mp ab) (sym _ _ ((p.2.2 ei ta).mp et))
    (sym _ _ ((ij b).mpr ((q.2.2 ej tb).mp et)))
  have uv := (q.1.2.2 xv u).mp (local_incidence ((p.1.2.2 xu x).mp (.inl am_refl)))
  exact ge_touch (frame_direction.mp uv) ((p.2.2 xu ta).mp xt)
    (sym _ _ ((same v).mpr (sym _ _ ((q.2.2 xv tb).mp xt))))

/-- Compare outputs in their common direction. If no contact joins
    them, the bridge rules out a contact between the inputs as well.
    The second input then lies on the reference direction. -/
theorem pencil_live (sym : ∀ x y, Q x y → Q y x)
    (axis : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
    (ee : Q e e) (xt : Q x t)
    (p : Contact.Paired Q H G) (q : Contact.Paired Q A B)
    (ei : H e i) (ej : A e j) (ij : Contact.Row Q i j)
    (xu : H x u) (xv : A x v) : Contact.Row Q u v := by
  have uv := (q.1.2.2 xv u).mp (local_incidence ((p.1.2.2 xu x).mp (.inl am_refl)))
  rcases uv with vu|disjoint
  · exact am_rev vu
  have ex : Contact.A Q e x := by
    right
    rintro ⟨a,ea,xa⟩
    have row := pencil_bridge sym p q ei ej ij xu xv ea xa
    obtain ⟨b,tb⟩ := p.2.1.1 t
    have ub := (p.2.2 xu tb).mp xt
    exact disjoint ⟨b,ub,(row b).mp ub⟩
  obtain ⟨_,_,m,h⟩ := overlap_reach axis sym ee ex xt
  exact overlap_pin axis sym ee m h p q ei ej xu xv ij

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- Agreement at one unit determines every entry. Positive answers
    provide all the information needed about the input row. -/
theorem pencil_pin (ee : Q e e) (r : SameViews Q R) (s : SameViews Q S)
    (agree : ∀ a, R e a ↔ S e a) : ∀ x y, R x y ↔ S x y := by
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  have p := views_paired sym r
  have q := views_paired sym s
  obtain ⟨i,ei⟩ := p.1.1 e
  obtain ⟨j,ej⟩ := q.1.1 e
  have ij : Contact.Row Q i j := fun b => (ei b).symm.trans ((agree b).trans (ej b))
  intro x y
  obtain ⟨u,xu⟩ := p.1.1 x
  obtain ⟨v,xv⟩ := q.1.1 x
  refine (xu y).trans (Iff.trans ?_ (xv y).symm)
  constructor
  · intro uy
    obtain ⟨t,ty⟩ := p.2.1.2.1 y
    have xt := (p.2.2 xu ty).mpr uy
    exact (pencil_live sym axis ee xt p q ei ej ij xu xv y).mp uy
  intro vy
  obtain ⟨t,ty⟩ := q.2.1.2.1 y
  have xt := (q.2.2 xv ty).mpr vy
  exact (pencil_live sym axis ee xt p q ei ej ij xu xv y).mpr vy

/-- A single positive cell determines the entire admissible table.
    Move a unit to its row, apply the preceding result and cancel
    the common change of rows by surjectivity. -/
theorem pencil_cell_unique (r : SameViews Q R) (s : SameViews Q S) (rx : R x y) (sx : S x y) :
    ∀ a b, R a b ↔ S a b := by
  have sym := bare_symmetric bare
  obtain ⟨t,ty⟩ := (views_paired sym r).2.1.2.1 y
  have xt := (ty x).mpr rx
  obtain ⟨e,_,_,ee,ex,_⟩ := bare_cover bare xt
  obtain ⟨_,_,m,h⟩ := overlap_reach (overlap_uniform_of_entry sym ret) sym ee ex xt
  obtain ⟨T,tv,row,_⟩ := views_table sym m
  have same := overlap_equal sym r s (x:=x) (e:=x) (.inl am_refl) rx sx
  have all := pencil_pin bare ret ee (views_product sym tv r) (views_product sym tv s)
    (fun b => (views_through r (row e x h)).trans
      ((same b).trans (views_through s (row e x h)).symm))
  intro a b
  obtain ⟨d,da⟩ := m.1.2.1 a
  exact (views_through r (row d a da)).symm.trans
    ((all d b).trans (views_through s (row d a da)))

end

/-! ## RHPencilFamily -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R : X → X → Prop}
variable {e k t x : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- A witness at a single contact reproduces the entire table
    under repeated reading. The two factors coincide. -/
theorem pencil_square (ee : Q e e) (r : SameViews Q R) :
    ∃ T, SameViews Q T ∧ ∀ a b, R a b ↔ ReadThrough Q T T a b := by
  have sym := bare_symmetric bare
  have p := views_paired sym r
  obtain ⟨x,ex⟩ := p.1.1 e
  have along := (p.1.2.2 ex e).mp (.inl am_refl)
  obtain ⟨a,_,hit⟩ := overlap_hit sym ee r
  obtain ⟨T,b,t,xb,sq,_⟩ := (ret e x ee along Q (views_self Q) a).mp ((ex a).mp hit)
  exact ⟨T,t,pencil_cell_unique bare ret r (views_product sym t t) ((ex b).mpr xb) sq⟩

/-- A live reference reaches every live point of its direction.
    The table carrying it there is unique on every cell. -/
theorem pencil_transport (kt : Q k t) (kx : Contact.A Q k x) (live : ∃ b, Q x b) :
    ∃ R, SameViews Q R ∧ (∀ b, R k b ↔ Q x b) ∧
      ∀ S, SameViews Q S → (∀ b, S k b ↔ Q x b) → ∀ a b, R a b ↔ S a b := by
  obtain ⟨b,xb⟩ := live
  have sym := bare_symmetric bare
  have axis := overlap_uniform_of_entry sym ret
  obtain ⟨e,_,_,ee,ek,_⟩ := bare_cover bare kt
  obtain ⟨_,_,p,h⟩ := overlap_reach axis sym ee ek kt
  have ex := local_incidence ((p.1.2.2 h x).mpr (local_incidence kx))
  obtain ⟨_,_,q,v⟩ := overlap_reach axis sym ee ex xb
  have m := repeat_paired.mpr (sc_join (rb_shift_back (repeat_paired.mp p)) (repeat_paired.mp q))
  obtain ⟨R,r,row,_⟩ := views_table sym m
  have name := row k x ⟨e,h,v⟩
  exact ⟨R,r,name,fun _ s other => pencil_cell_unique bare ret r s ((name b).mpr xb) ((other b).mpr xb)⟩

/-- Existence of a reading in the direction of any live point
    is equivalent to the cell occurring in one admissible table. -/
theorem pencil_visible (kt : Q k t) (x : X) :
    (∃ a, Contact.A Q k a ∧ Q x a) ↔ ∃ R, SameViews Q R ∧ R k x := by
  have sym := bare_symmetric bare
  constructor
  · rintro ⟨a,ka,xa⟩
    obtain ⟨R,r,row,_⟩ := pencil_transport bare ret kt ka ⟨x,sym _ _ xa⟩
    exact ⟨R,r,(row x).mpr (sym _ _ xa)⟩
  rintro ⟨R,r,hit⟩
  have p := views_paired sym r
  obtain ⟨a,ka⟩ := p.1.1 k
  exact ⟨a,(p.1.2.2 ka k).mp (.inl am_refl),sym _ _ ((ka x).mp hit)⟩

end

/-! ## RHPencilReturn -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y i j k z o e f a b d p t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
include bare

/-- Restricted testing is sufficient for the positive return on
    any axis. In particular, silence there would contradict a hit. -/
theorem pencil_positive (read : ∀ k x t, Q k k → (Contact.Row Q x e ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro k x t kk kx xt
  rcases read k x t kk (.inr kx) xt with quiet|⟨T,m,all⟩
  · obtain ⟨g,f,i,gg,gk,fi,off⟩ := bare_cover bare kk
    rcases read g k k gg (.inr gk) kk with no|⟨T,m,all⟩
    · exact (no k gk kk).elim
    obtain ⟨b,_,kb,hit⟩ := all Q (views_self Q)
    obtain ⟨_,_,p,step⟩ := overlap_move (bare_symmetric bare) gk m ⟨b,kb,hit⟩
    have gx := local_incidence ((p.1.2.2 step x).mpr (local_incidence kx))
    exact (bare_active bare gg fi off (k:=k) (fun h => h k gk kk) gx xt quiet).elim
  exact ⟨T,m,fun S h => (all S h).imp (fun _ line => line.2)⟩

omit bare in
theorem pencil_reference (ej : Q e j) (read : ∀ k x t, Q k k → (Contact.Row Q x e ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
  intro k kk
  rcases read k e j kk (.inl am_refl) ej with quiet|⟨_,_,all⟩
  · exact .inl quiet
  exact .inr ((all Q (views_self Q)).imp (fun _ h => ⟨h.1,h.2.1⟩))

/-- A reference row needs only one ordinary contact. The projection
    equation supplies a unit and a paired action carrying it to that row. -/
theorem pencil_from_hit (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) (ij : Q i j)
    (test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q i a) ∨ ∃ a, Contact.A Q k a ∧ Q i a) (kk : Q k k) (x : X) :
    (∀ a, Contact.A Q k a → ¬ Q x a) ∨ ∃ a, Contact.A Q k a ∧ Q x a := by
  obtain ⟨e,_,_,ee,ei,_⟩ := bare_cover bare ij
  obtain ⟨_,_,p,m⟩ := overlap_reach live (bare_symmetric bare) ee ei ij
  refine pencil_all bare live ee ?_ kk x
  intro g gg
  rcases test g gg with no|⟨a,ga,ia⟩
  · left
    intro b gb eb
    obtain ⟨a,ba⟩ := p.2.1.1 b
    exact no a ((p.2.1.2.2 ba g).mp gb) ((p.2.2 m ba).mp eb)
  obtain ⟨b,ba⟩ := p.2.1.2.1 a
  exact .inr ⟨b,(p.2.1.2.2 ba g).mpr ga,(p.2.2 m ba).mpr ia⟩

/-- The support decision restricted to one row is precisely enough.
    The family of tables is already recovered by the entry equations. -/
theorem pencil_boundary (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a) :
    ((∃ x y, Q x y) ∧ (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∃ a, Contact.A Q e a ∧ Q x a) ∨ ¬ ∃ a, Contact.A Q e a ∧ Q x a)) ↔
    ∃ e, Q e e ∧ ∀ k, Q k k →
      (∃ R, SameViews Q R ∧ R k e) ∨ ¬ ∃ R, SameViews Q R ∧ R k e := by
  constructor
  · rintro ⟨hit,dec⟩
    obtain ⟨e,_,ee,_⟩ := bare_unit bare hit
    refine ⟨e,ee,?_⟩
    intro k kk
    have vis := pencil_visible bare ret kk e
    exact (dec k e kk (.inr ee)).imp vis.mp (fun no h => no (vis.mpr h))
  rintro ⟨e,ee,fixed⟩
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  have test : ∀ k, Q k k →
    (∀ a, Contact.A Q k a → ¬ Q e a) ∨ ∃ a, Contact.A Q k a ∧ Q e a := by
    intro k kk
    rcases fixed k kk with h|n
    · exact .inr ((pencil_visible bare ret kk e).mpr h)
    exact .inl (fun a ka ea => n ((pencil_visible bare ret kk e).mp ⟨a,ka,ea⟩))
  refine ⟨⟨e,e,ee⟩,fun k x kk _ => ?_⟩
  rcases pencil_all bare live ee test kk x with quiet|hit
  · exact .inr (fun ⟨a,ka,xa⟩ => quiet a ka xa)
  exact .inl hit

omit bare in
/-- Compare the two inputs directly, before either solution graph. -/
theorem pencil_forward (given : (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a) := by
  obtain ⟨base,i,j,ij,read⟩ := given
  have live := pencil_positive base read
  have test := pencil_reference ij read
  refine ⟨⟨i,j,ij⟩,base,overlap_upgrade base (overlap_entry base live) ?_⟩
  intro k x kk _
  rcases pencil_from_hit base live ij test kk x with quiet|hit
  · exact .inr (fun ⟨a,ka,xa⟩ => quiet a ka xa)
  exact .inl hit

omit bare in
theorem pencil_reverse (prior : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    (∀ e x, Q e e → (Contact.A Q e x ∨ Q x x) →
      (∀ a, Contact.A Q e a → ¬ Q x a) ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, Contact.A Q e a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)) :
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z) ∧
    ∃ i j, Q i j ∧ ∀ k x t, Q k k → (Contact.Row Q x i ∨ Contact.A Q k x) → Q x t →
        (∀ a, Contact.A Q k a → ¬ Q x a) ∨
        ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
          ∃ a, Contact.A Q k a ∧ S x a ∧ ReadThrough Q T (ReadThrough Q S T) k a := by
  obtain ⟨hit,base,all⟩ := prior
  obtain ⟨e,_,ee,_⟩ := bare_unit base hit
  refine ⟨base,e,e,ee,?_⟩
  intro k x t kk whereAt _
  rcases whereAt with row|kx
  · exact all k x kk (.inr ((row x).mpr (bare_symmetric base x e ((row e).mpr ee))))
  exact all k x kk (.inl kx)

end

/-! ## RHPencilSeparate -/
section
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q : X → X → Prop}
variable {x y u v i j k z o e f a b c d p r s t : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (live : ∀ e x t, Q e e → Contact.A Q e x → Q x t →
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a)
include bare live
variable (dec : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨ ∃ t, Q x t)
include dec

omit bare in
theorem pencil_axis : ∀ e x, Q e e → Contact.A Q e x → Origin Q x ∨
      ∃ T, SameViews Q T ∧ ∀ S, SameViews Q S →
        ∃ a, S x a ∧ ReadThrough Q T (ReadThrough Q S T) e a := by
  intro e x ee ex
  rcases dec e x ee ex with blank|⟨t,xt⟩
  · exact .inl blank
  exact .inr (live e x t ee ex xt)

/-- At unit directions every simultaneous projection preserves and
    reflects agreement. Only rows on the axis need classification. -/
theorem pencil_agreement (ff : Q f f) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y ↔ Contact.Agree Q f u v := by
  have axis := pencil_axis live dec
  apply link (Contact.Agree Q f)
  intro e ee j i ji off k r s a b active jr ea eb ra sb
  have edge : ActiveLink Q r s a b :=
    fun _ good => good e ee j i ji off k r s a b active jr ea eb ra sb
  have same := projection_diagonal bare edge
  rcases overlap_axis_compare bare axis ee ea eb with ab|ne
  · exact ⟨fun _ t _ => ab t,fun _ t _ => same.mpr ab t⟩
  have rs : ¬ Contact.Row Q r s := fun h => ne (same.mp h)
  constructor
  · intro fr t ft
    have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
      fun c ec fc => pencil_not_distinct bare live ee ji off ff
        (fun h => h c ec fc) jr fr rs
    exact ⟨fun ha => (pencil_miss bare live ff silent ea ft ha).elim,
           fun hb => (pencil_miss bare live ff silent eb ft hb).elim⟩
  intro ab
  have silent : ∀ c, Contact.A Q e c → ¬ Q f c :=
    fun c ec fc => ne (bare_separate bare ee ji off (k:=f) (fun h => h c ec fc) ea eb ab)
  have fj := (overlap_polar bare axis ee ff silent j).mpr off
  obtain ⟨_,_,p,h⟩ := overlap_reach live (bare_symmetric bare) ff fj ji
  exact fun t ft => jr t (local_incidence ((p.1.2.2 h t).mp (local_incidence ft)))

theorem pencil_agreement_live (fi : Q f i) (link : ActiveLink Q x y u v) :
    Contact.Agree Q f x y ↔ Contact.Agree Q f u v := by
  obtain ⟨e,ee,dir⟩ := overlap_cover bare (pencil_axis live dec) fi
  have transfer {r s : X} : Contact.Agree Q f r s ↔ Contact.Agree Q e r s :=
    ⟨fun h t et => h t ((dir t).mp et),fun h t ft => h t ((dir t).mpr ft)⟩
  exact transfer.trans ((pencil_agreement bare live dec ee link).trans transfer.symm)

/-- At any positive column of a proposed comparison, the testing
    direction lies on the column's axis and can therefore be classified.
    This extends the equality even to directions of unknown status. -/
theorem pencil_agreement_all (k : X) (link : ActiveLink Q x y u v) :
    Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
  have atColumn {b t : X} (kt : Contact.A Q k t) (bt : Q b t) :
      Contact.Agree Q k x y ↔ Contact.Agree Q k u v := by
    obtain ⟨e,ee,dir⟩ := overlap_cover bare (pencil_axis live dec) (bare_symmetric bare _ _ bt)
    rcases dec e k ee ((dir k).mpr (local_incidence kt)) with zero|⟨i,ki⟩
    · have all (c : X) : Contact.A Q k c := .inr (fun ⟨a,ka,_⟩ => zero a ka)
      have row {r s : X} : Contact.Agree Q k r s ↔ Contact.Row Q r s :=
        ⟨fun h a => h a (all a),fun h a _ => h a⟩
      exact row.trans ((projection_diagonal bare link).trans row.symm)
    exact pencil_agreement_live bare live dec ki link
  exact ⟨fun h t kt =>
      ⟨fun ut => ((atColumn kt ut).mp h t kt).mp ut,fun vt => ((atColumn kt vt).mp h t kt).mpr vt⟩,
    fun h t kt =>
      ⟨fun xt => ((atColumn kt xt).mpr h t kt).mp xt,fun yt => ((atColumn kt yt).mpr h t kt).mpr yt⟩⟩

end

/-! ## RHPencilValues -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T A : X → X → Prop}
variable {x y v i k z o e a b d p r s t w : X}
variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret

/-- A live row on the axis is detected in a view at the reference. -/
theorem pencil_scalar_hit (ee : Q e e) (ez : Contact.A Q e z) (zt : Q z t) :
    ∃ S, SameViews Q S ∧ S e z := by
  have live := overlap_uniform_of_entry (bare_symmetric bare) ret
  exact (pencil_visible bare ret ee z).mp (pencil_move_hit bare live ee ez zt (.inl am_refl) ee)

/-- Scalars with the same readings in all admissible tables have
    the same complete row. A single positive entry supplies a test. -/
theorem pencil_scalar_eq (ee : Q e e) (ez : Contact.A Q e z) (ew : Contact.A Q e w)
    (same : ∀ S, SameViews Q S → (S e z ↔ S e w)) : Contact.Row Q z w := by
  have sym := bare_symmetric bare
  have see {S} (s : SameViews Q S) (sz : S e z) (sw : S e w) : Contact.Row Q z w := by
    obtain ⟨i,ei⟩ := (views_paired sym s).1.1 e
    have zi := sym _ _ ((ei z).mp sz)
    obtain ⟨_,_,p,h⟩ := overlap_reach (overlap_uniform_of_entry sym ret) sym ee ez zi
    exact ge_touch (frame_direction.mp (local_incidence ((p.1.2.2 h w).mp (local_incidence ew))))
      zi (sym _ _ ((ei w).mp sw))
  intro a
  constructor
  · intro za
    obtain ⟨S,s,sz⟩ := pencil_scalar_hit bare ret ee ez za
    exact (see s sz ((same S s).mp sz) a).mp za
  intro wa
  obtain ⟨S,s,sw⟩ := pencil_scalar_hit bare ret ee ew wa
  exact (see s ((same S s).mpr sw) sw a).mpr wa

/-- At any positive cell of any admissible table, the corresponding
    scalar already exists and is unique up to equality of rows. -/
theorem pencil_positive_value (ee : Q e e) (r : SameViews Q R) (yx : R y x) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∃ z, value x y z ∧ R e z ∧ ∀ w, value x y w → Contact.Row Q z w := by
  intro value
  obtain ⟨z,ez,rz⟩ := overlap_hit (bare_symmetric bare) ee r
  have v : value x y z := ⟨ez,fun _ s =>
    ⟨fun sy => (pencil_cell_unique bare ret r s yx sy e z).mp rz,
     fun sz => (pencil_cell_unique bare ret r s rz sz y x).mp yx⟩⟩
  exact ⟨z,v,rz,fun _ w => pencil_scalar_eq bare ret ee ez w.1
    (fun S s => (v.2 S s).symm.trans (w.2 S s))⟩

/-- The original table is recovered exactly as the level one of
    the scalar graph, without a decision on any other cell. -/
theorem pencil_level_one (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    Q y x ↔ value x y e := by
  intro value
  refine ⟨fun yx => ⟨.inl am_refl,?_⟩,fun h => (h.2 Q (views_self Q)).mpr ee⟩
  intro R r
  exact ⟨fun h => (pencil_cell_unique bare ret (views_self Q) r yx h e e).mp ee,
    fun h => (pencil_cell_unique bare ret (views_self Q) r ee h y x).mp yx⟩

omit bare ret in
/-- The blank reading is characterized by absence from all tables. -/
theorem pencil_level_zero (sym : ∀ x y, Q x y → Q y x) (zero : Origin Q o) (e x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    (¬ ∃ R, SameViews Q R ∧ R y x) ↔ value x y o := by
  intro value
  have no {R} (r : SameViews Q R) : ¬ R e o := by
    obtain ⟨i,ei⟩ := views_row (views_reverse r) e
    exact fun h => zero i (sym _ _ ((ei o).mp h))
  exact ⟨fun h => ⟨.inr (fun ⟨a,_,oa⟩ => zero a oa),
    fun R r => ⟨fun rx => (h ⟨R,r,rx⟩).elim,fun ro => (no r ro).elim⟩⟩,
    fun h ⟨R,r,rx⟩ => no r ((h.2 R r).mp rx)⟩

/-- A value, when represented, has a unique row.
    The case split is needed exactly for representation by either a
    blank or a scalar with a positive row. -/
theorem pencil_value_iff (ee : Q e e) (x y : X) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ((∃ R, SameViews Q R ∧ R y x) ∨ ¬ ∃ R, SameViews Q R ∧ R y x) ↔
      ∃ z, value x y z ∧ (Origin Q z ∨ ∃ t, Q z t) := by
  intro value
  have sym := bare_symmetric bare
  constructor
  · rintro (⟨R,r,yx⟩|absent)
    · obtain ⟨z,h,rz,_⟩ := pencil_positive_value bare ret ee r yx
      obtain ⟨i,ei⟩ := views_row (views_reverse r) e
      exact ⟨z,h,.inr ⟨i,sym _ _ ((ei z).mp rz)⟩⟩
    obtain ⟨o,_,_,zero,_⟩ := (bare e e e).mp ee
    exact ⟨o,(pencil_level_zero sym zero e x y).mp absent,.inl zero⟩
  rintro ⟨z,v,zero|⟨t,zt⟩⟩
  · exact .inr ((pencil_level_zero sym zero e x y).mpr v)
  obtain ⟨S,s,sz⟩ := pencil_scalar_hit bare ret ee v.1 zt
  exact .inl ⟨S,s,(v.2 S s).mpr sz⟩

theorem pencil_value_unique (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ x y z w, value x y z → value x y w → Contact.Row Q z w := by
  intro value x y z w v h
  exact pencil_scalar_eq bare ret ee v.1 h.1 (fun R r => (v.2 R r).symm.trans (h.2 R r))

end

/-! ## RHViewsSelection -/
section
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)
variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e : X}
variable {K L : X → X → X → Prop}

/-- Inverses are obtained by interchanging the two tables in
    the output match. Neither unique point names nor choice is needed. -/
theorem views_inverse (sym : ∀ a b, Q a b → Q b a) (r : SameViews Q R) :
    ∃ S, SameViews Q S ∧
      (∀ x y, ReadThrough Q R S x y ↔ Q x y) ∧
      (∀ x y, ReadThrough Q S R x y ↔ Q x y) := by
  have p := views_paired sym r
  have inv := repeat_paired.mpr (rb_shift_back (repeat_paired.mp p))
  obtain ⟨S,s,row,_⟩ := views_table sym inv
  refine ⟨S,s,?_,?_⟩
  · intro x y
    obtain ⟨i,xi⟩ := p.1.1 x
    exact (views_through s xi).trans (row i x xi y)
  intro x y
  obtain ⟨i,ix⟩ := p.1.2.1 x
  exact (views_through r (row x i ix)).trans (ix y)

/-- The value of a cell is its answer in every table with the same views. -/
theorem views_match (sym : ∀ a b, Q a b → Q b a) :
    Contact.Match Q x y u v ↔ ∀ R, SameViews Q R → (R x y ↔ R u v) := by
  constructor
  · intro h R m
    have p := views_paired sym m
    obtain ⟨i,xi⟩ := p.1.1 x
    obtain ⟨j,uj⟩ := p.1.1 u
    exact (xi y).trans ((h _ _ p i j xi uj).trans (uj v).symm)
  intro h H G p i j xi uj
  obtain ⟨R,m,row,_⟩ := views_table sym p
  exact (row x i xi y).symm.trans ((h R m).trans (row u j uj v))

theorem views_multiply (sym : ∀ a b, Q a b → Q b a) :
    (∃ H G, Contact.Paired Q H G ∧ H e u ∧ H x y) ↔
    (∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q u t) ∧ (∀ t, R x t ↔ Q y t)) := by
  constructor
  · rintro ⟨_,_,p,eu,xy⟩
    obtain ⟨R,m,row,_⟩ := views_table sym p
    exact ⟨R,m,row e u eu,row x y xy⟩
  rintro ⟨_,m,eu,xy⟩
  exact ⟨_,_,views_paired sym m,eu,xy⟩

/-- Recover both equalities directly from a normalized solution,
    separately from the proof which starts at those equalities. -/
theorem views_recover (s : rax_solution Q e K L) (ee : Q e e) :
    (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y) := by
  have old := opposed_all (axisread_criterion.mp ⟨e,K,L,ee,s⟩).2
  obtain ⟨once,center⟩ := views_criterion.mpr (views_equivalent.mpr old)
  exact ⟨⟨e,e,ee⟩,once,center ⟨e,e,ee⟩⟩

/-- One cubic selects both graphs. The formula and the input use
    only the table, its directions, its views and the joint readings. -/
theorem views_select (given : (∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) :
    (∃ e, Q e e) ∧ ∀ e, Q e e →
    let add (a x y : X) := ∃ o, Origin Q o ∧ ActiveLink Q o a x y
    let mul (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
      ∃ R, SameViews Q R ∧ (∀ t, R e t ↔ Q a t) ∧ (∀ t, R x t ↔ Q y t)
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    let S (z b a : X) := ∃ c d r, add e z c ∧ mul c c d ∧ mul c d r ∧ mul r b a
    let C (x y a : X) := ∃ z, value x y z ∧ S z e a
    let B (x y b : X) := ∃ z t o, value x y z ∧ Origin Q o ∧
      add z t o ∧ (S t b e ∨ (S t e o ∧ Origin Q b))
    rax_solution Q e C B ∧
    (∀ K L, rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    (∀ K L, Concise.ContactInput.observe Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b)) ∧
    ((∀ x y z, hs_dual C x y z ↔ B x y z) ∧ (∀ x y z, hs_dual B x y z ↔ C x y z)) ∧
    (∀ x y, Q x y ↔ Links B x y) ∧
    (∃ o b c, Origin Q o ∧ add e e b ∧ add b e c ∧
      ∀ i j, Concise.ContactInput.observe Q e (rgc_eval Q e o i) (rgc_partner Q e o j) ↔
        Contact.Row Q i c ∧ Contact.Row Q j c) ∧
    hs_member C B (((∃ x y, Q x y) ∧
    (∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z ∧
      (Contact.Agree Q z x o ∨ ∃ R, SameViews Q R ∧ R z x)) ∧
    (∀ R, SameViews Q R ↔ ∃ T, SameViews Q T ∧
      (∀ x y, R x y ↔ ReadThrough Q T T x y) ∧
      ∀ S, SameViews Q S → ∀ x y, ReadThrough Q T S x y ↔ ReadThrough Q S T x y)) ∧ ∀ Z, Z ↔ hs_member C B Z) := by
  have old := views_forward (views_from_joint given.2.1 (fun _ R => (given.2.2 R).mp))
  have sym := (opposed_split old).1
  have link := active_links (active_normal (PairLink Q) recenter_rev recenter_join old)
  obtain ⟨mark,all⟩ := opposed_select ⟨given.1,old⟩
  refine ⟨mark,?_⟩
  intro e ee add mul value S C B
  obtain ⟨⟨_,solve,observe,_⟩,_,⟨o,b,c,zero,eb,bc,powers⟩,_⟩ := all e ee
  let A₀ (a x y : X) := ∃ o, Origin Q o ∧ PairLink Q o a x y
  let M₀ (a x y : X) := (Origin Q a ∧ Origin Q y) ∨
    ∃ H G, Contact.Paired Q H G ∧ H e a ∧ H x y
  let S₀ (z b a : X) := ∃ c d r, A₀ e z c ∧ M₀ c c d ∧ M₀ c d r ∧ M₀ r b a
  have sums (a x y : X) : A₀ a x y ↔ add a x y :=
    exists_congr (fun w => and_congr Iff.rfl (link w a x y).symm)
  have products (a x y : X) : M₀ a x y ↔ mul a x y :=
    or_congr Iff.rfl (views_multiply sym)
  have cubic (z b a : X) : S₀ z b a ↔ S z b a :=
    exists_congr (fun c => exists_congr (fun d => exists_congr (fun r =>
      and_congr (sums e z c) (and_congr (products c c d)
        (and_congr (products c d r) (products r b a))))))
  have cell (x y z : X) : (Contact.A Q e z ∧ Contact.Match Q y x e z) ↔ value x y z :=
    and_congr Iff.rfl (views_match sym)
  have pairs (K L : X → X → X → Prop) :
      rax_solution Q e K L ↔ (∀ x y a, K x y a ↔ C x y a) ∧ (∀ x y b, L x y b ↔ B x y b) := by
    apply (solve K L).trans
    have compact (x y a : X) :
        (∃ z, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ S₀ z e a) ↔ C x y a := by
      refine exists_congr ?_
      intro z
      exact ⟨fun ⟨d,m,s⟩ => ⟨(cell x y z).mp ⟨d,m⟩,(cubic _ _ _).mp s⟩,
        fun ⟨v,s⟩ => ⟨v.1,(views_match sym).mpr v.2,(cubic _ _ _).mpr s⟩⟩
    have partner (x y b : X) :
        (∃ z t w, Contact.A Q e z ∧ Contact.Match Q y x e z ∧ Origin Q w ∧
          A₀ z t w ∧ (S₀ t b e ∨ (S₀ t e w ∧ Origin Q b))) ↔ B x y b := by
      refine exists_congr (fun z => exists_congr (fun t => exists_congr (fun w => ?_)))
      have rest := and_congr (Iff.rfl (a:=Origin Q w)) (and_congr (sums z t w)
        (or_congr (cubic t b e) (and_congr (cubic t e w) (Iff.rfl (a:=Origin Q b)))))
      exact ⟨fun ⟨d,m,r⟩ => ⟨(cell x y z).mp ⟨d,m⟩,rest.mp r⟩,
        fun ⟨v,r⟩ => ⟨v.1,(views_match sym).mpr v.2,rest.mpr r⟩⟩
    exact ⟨fun ⟨h,g⟩ => ⟨fun x y a => (h x y a).trans (compact x y a),
      fun x y a => (g x y a).trans (partner x y a)⟩,
      fun ⟨h,g⟩ => ⟨fun x y a => (h x y a).trans (compact x y a).symm,
      fun x y a => (g x y a).trans (partner x y a).symm⟩⟩
  have sol := (pairs C B).mpr ⟨fun _ _ _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩
  exact ⟨sol,pairs,fun K L => (observe K L).trans ((solve K L).symm.trans (pairs K L)),
    hs_group_duality sol,unitrow_readback sol ee,
    ⟨o,b,c,zero,(sums _ _ _).mp eb,(sums _ _ _).mp bc,powers⟩,
    (hs_member_rule sol _).mp ⟨views_recover sol ee,hs_member_rule sol⟩⟩

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
