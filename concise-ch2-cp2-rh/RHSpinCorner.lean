import RHSpinDiagonal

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

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- The two diagonals are observed after the same unit step.
    Pulling (5) back forces the projection of c to contact itself. -/
theorem spin_pull (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b)
    (fd : LocalStep Q e f f d) (ce : Q c e) (m : Contact.Match Q c c d d)
    (fb : Contact.A Q f b) (cb : Contact.Agree Q f c b) : Q b c := by
  have eval := lift_equality.mp eq
  obtain ⟨de,keep⟩ := spin_step_axis sym loop run fe eq reach (.inl (fun _ => Iff.rfl)) fd
  have df := (keep f (.inl (fun _ => Iff.rfl))).mp ff
  obtain ⟨a,ea⟩ := eval.1 e
  have fa : sx_quiet Q f a := by
    intro t ft at'
    exact fe t ft (((lift_step sym eq).2.2 ea t ft).mpr at')
  have axis := (spin_axis sym loop run eq fe).mp fa
  have read : Contact.Agree Q d f e :=
    (frame_directional sym).mpr (rb_shift_meet sym (sym _ _ df) (sym _ _ de))
  have da := (eval.2 d f e d a fd ea).mp read
  have ca := spin_diagonal sym loop run fe eq reach proj de ce m axis da
  obtain ⟨v,bv,vc⟩ := spin_step_back sym loop run fe eq reach ce fb cb
  have be := (eval.2 c b e v a bv ea).mpr (fun t ct => (vc t).trans (ca t ct))
  exact (be c (.inl (fun _ => Iff.rfl))).mpr (sym _ _ ce)

/-- At a corner d obtained by taking one step from f, its answer c
    agrees on f with every answer j at e. In particular j contacts
    itself. This does not require an extra comparison at e. -/
theorem spin_corner (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b) (ej : TurnAt Q f e e j) :
    Q j j ∧ ∃ d c, Q d e ∧ Q d f ∧ Q c e ∧ sx_quiet Q d c ∧ Contact.Agree Q f c j := by
  obtain ⟨d,fd⟩ := (lift_equality.mp eq).1 f
  obtain ⟨de,keep⟩ := spin_step_axis sym loop run fe eq reach (.inl (fun _ => Iff.rfl)) fd
  have df := (keep f (.inl (fun _ => Iff.rfl))).mp ff
  obtain ⟨c,dc⟩ := one d
  have ce := (spin_mark sym ff loop fe dc).mp df
  have m := dc.2.2 d c df ce dc.1
  obtain ⟨b,fb,cb⟩ := proj c
  have bc := spin_pull sym loop run ff fe eq reach proj fd ce m fb cb
  have jc := (ej.2.2 d c df ce dc.1 Eq Eq (repeat_paired.mpr (sc_refl Q)) j d rfl rfl).mpr de
  have fj := spin_other_axis sym loop run eq fe reach proj ej.1
  obtain ⟨_,_,p,h⟩ := (reach j fj).resolve_left (fun z => z c jc)
  have bj := ge_touch ((p.1.2.2 h b).mp (total_aligned_flip (frame_direction.mp fb))) bc jc
  have cj : Contact.Agree Q f c j := fun t ft => (cb t ft).trans (bj t)
  exact ⟨(cj j fj).mp (sym _ _ jc),d,c,de,df,ce,dc.1,cj⟩

/-- On the e-axis the second comparison follows by replacing the
    two corners with their projections onto the relevant axes. -/
theorem spin_axis_match (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (reach : ∀ t, Contact.A Q f t → Origin Q t ∨ ∃ H G, sc_pair Q H G ∧ H f t)
    (proj : ∀ x, ∃ b, Contact.A Q f b ∧ Contact.Agree Q f x b) (ej : TurnAt Q f e e j)
    (xu : TurnAt Q f e x u) (ex : Contact.A Q e x) : Contact.Match Q u j e x := by
  obtain ⟨_,d,c,de,df,ce,miss,cj⟩ := spin_corner sym loop run ff fe eq one reach proj ej
  have quiet := spin_response sym loop run ff fe xu ((spin_axis sym loop run eq fe).mpr ex)
  have fu := spin_other_axis sym loop run eq fe reach proj quiet
  have same := (frame_directional sym).mpr (rb_shift_meet sym de loop)
  intro H G r i k ui ek
  obtain ⟨l,dl⟩ := r.1.1 d
  obtain ⟨t,tx⟩ := r.2.1.2.1 x
  have fi := (r.1.2.2 ui f).mp fu
  have et := (r.2.1.2.2 tx e).mpr ex
  have m := xu.2.2 d c df ce miss H G r i l ui dl
  have ji : Q i j ↔ Q i c :=
    ⟨fun q => sym _ _ ((cj i fi).mpr (sym _ _ q)),fun q => sym _ _ ((cj i fi).mp (sym _ _ q))⟩
  exact ji.trans (m.trans ((r.2.2 dl tx).symm.trans ((same t et).trans (r.2.2 ek tx))))

#print axioms spin_pull
#print axioms spin_corner
#print axioms spin_axis_match
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
