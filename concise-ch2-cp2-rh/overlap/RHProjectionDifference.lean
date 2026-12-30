import RHProjectionPoint

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q : X → X → Prop}
variable {x y z i k t a b e f g u v d o w : X}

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

/-- Displacement by the same live row preserves and reflects equality
    of whole rows, even for two different names of the blank. -/
theorem projection_cancel (zero : Origin Q o) (blank : Origin Q w) (kt : Q k t)
    (left : ActiveLink Q x k a o) (right : ActiveLink Q y k b w) :
    Contact.Row Q x y ↔ Contact.Row Q a b := by
  apply Iff.trans _ (projection_compare bare zero blank kt left right)
  exact ⟨fun xy => projection_rename left (fun row => zero t ((row t).mp kt))
    xy (fun _ => Iff.rfl),fun link => bare_projection_cancel bare (projection_flip link)⟩

/-- One positive second slot suffices for both pairs to have a common
    representative, unique up to its row. -/
theorem projection_common (zero : Origin Q o) (yt : Q y t) :
    ActiveLink Q x y u v ↔
      ∃ d, ActiveLink Q x y d o ∧ ActiveLink Q u v d o ∧
        ∀ b w, Origin Q w → ActiveLink Q x y b w → Contact.Row Q d b := by
  constructor
  · intro link
    obtain ⟨d,left⟩ := projection_difference bare zero yt x
    refine ⟨d,left,active_join (active_rev link) left,?_⟩
    intro b w blank other
    exact (projection_compare bare zero blank yt left other).mp (fun _ _ => Iff.rfl)
  rintro ⟨_,left,right,_⟩
  exact active_join left (active_rev right)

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

#print axioms projection_flip
#print axioms projection_rename
#print axioms projection_difference
#print axioms projection_zero
#print axioms projection_unique
#print axioms projection_compare
#print axioms projection_cancel
#print axioms projection_common
#print axioms projection_opposite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
