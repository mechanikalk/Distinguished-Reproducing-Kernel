import RHPolarBridge

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q R S T H G A B : X → X → Prop}
variable {x y u v i j k z o e f a b c d p q r s t w g h m n l : X}

variable (bare : ∀ x k t, Q k t ↔ ∃ o d z, Origin Q o ∧
      ActiveLink Q x k d o ∧ ActiveLink Q d o x z ∧ Q t z)
variable (ret : ∀ e x, Q e e → Contact.A Q e x → ∀ S, SameViews Q S → ∀ a,
      S x a ↔ ∃ T b, SameViews Q T ∧ Q x b ∧ ReadThrough Q T T e b ∧
        ReadThrough Q T (ReadThrough Q S T) e a)
include bare ret
variable (total : ∀ x, Origin Q x ∨ ∃ t, Q x t)
include total

/-- Carry a scalar to another unit direction without choosing a map
    between the two axes. A single nonempty cell pins the transfer. -/
theorem polar_represent (ee : Q e e) (ff : Q f f) (ea : Contact.A Q e a) :
    ∃ b, Contact.A Q f b ∧ ∀ R, SameViews Q R → (R f b ↔ R e a) := by
  rcases total a with zero|⟨i,ai⟩
  · exact ⟨a,polar_zero_axis zero f,fun _ r =>
      ⟨fun h => (polar_quiet bare zero (polar_adj bare r) h).elim,
       fun h => (polar_quiet bare zero (polar_adj bare r) h).elim⟩⟩
  obtain ⟨R,r,ra⟩ := pencil_scalar_hit bare ret ee ea ai
  obtain ⟨b,fb,rb⟩ := overlap_hit (bare_symmetric bare) ff r
  exact ⟨b,fb,fun _ s =>
    ⟨fun sb => (pencil_cell_unique bare ret r s rb sb e a).mp ra,
     fun sa => (pencil_cell_unique bare ret r s ra sa f b).mp rb⟩⟩

omit total in
theorem polar_orthogonal (ff : Q f f)
    (off : ∀ t, Contact.A Q e t → ¬ Q f t)
    (ea : Contact.A Q e a) (fb : Contact.A Q f b) (r : SameViews Q R) : ¬ R a b := by
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  have p := views_paired sym r
  obtain ⟨u,au⟩ := p.1.1 a
  exact fun h => pencil_miss bare live ff off ((p.1.2.2 au e).mp ea) fb ((au b).mp h)

/-- Realize two scalars and their sum using one point, evaluated on
    two perpendicular units and their sum. Only first-slot additivity
    enters this construction. -/
theorem polar_pair (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ a b c, Contact.A Q e a → Contact.A Q e b → ActiveLink Q o a b c →
      ∃ f h d, ActiveLink Q o e f h ∧ value d e a ∧ value d f b ∧ value d h c := by
  intro value a b c ea eb ab
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,ff,off,back⟩ := overlap_perpendicular bare live ee
  obtain ⟨q,fq,qb⟩ := polar_represent bare ret total ee ff eb
  obtain ⟨h,ef⟩ := affine_total bare live ⟨e,e,ee⟩ total zero e f
  obtain ⟨d,aq⟩ := affine_total bare live ⟨e,e,ee⟩ total zero a q
  have first := polar_first bare ret total zero ee
  have ae : value a e a := ⟨ea,fun _ _ => Iff.rfl⟩
  have qf : value q f b := ⟨eb,qb⟩
  have qe := (pencil_level_zero sym zero e q e).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ff off (.inl am_refl) fq r h)
  have af := (pencil_level_zero sym zero e a f).mp
    (fun ⟨_,r,h⟩ => polar_orthogonal bare ret ee back (.inl am_refl) ea r h)
  have right (x : X) : ActiveLink Q o x o x := fun _ _ => Iff.rfl
  have left (x : X) := affine_interchange bare live ⟨e,e,ee⟩ total (right x)
  refine ⟨f,h,d,ef,first e a q d a o a aq (right a) ae qe,
    first f a q d o b b aq (left b) af qf,?_⟩
  have ha : value a h a := by
    have ah : Contact.Agree Q e e h := by
      have quiet : Contact.Agree Q e o f := fun t et =>
        ⟨fun ot => (zero t ot).elim,fun ft => (off t et ft).elim⟩
      exact (affine_direction bare live ⟨e,e,ee⟩ total e o f e h e
        ⟨o,zero,right e⟩ ⟨o,zero,ef⟩).mp quiet
    have eq : ∀ R, SameViews Q R → (R e a ↔ R h a) := by
      intro R r
      obtain ⟨t,ta⟩ := (views_paired sym r).2.1.2.1 a
      exact (ta e).symm.trans ((ah t (((views_paired sym r).2.1.2.2 ta e).mpr ea)).trans (ta h))
    exact ⟨ea,fun _ r => (eq _ r).symm⟩
  have hq : value q h b := by
    have quiet : Contact.Agree Q f o e := fun t ft =>
      ⟨fun ot => (zero t ot).elim,fun et => (back t ft et).elim⟩
    have fh := (affine_direction bare live ⟨e,e,ee⟩ total f o e f h f
      ⟨o,zero,right f⟩ ⟨o,zero,affine_interchange bare live ⟨e,e,ee⟩ total ef⟩).mp quiet
    refine ⟨eb,?_⟩
    intro R r
    obtain ⟨t,tq⟩ := (views_paired sym r).2.1.2.1 q
    exact (tq h).symm.trans (((fh t (((views_paired sym r).2.1.2.2 tq f).mpr fq)).symm).trans
      ((tq f).trans (qb R r)))
  exact first h a q d a b c aq ab ha hq

/-- Transpose the two readings, add in the first slot on both
    sides of the comparison, then transpose back. This avoids
    postulating linearity of conjugation. -/
theorem polar_second (zero : Origin Q o) (ee : Q e e) :
    let value (x y z : X) := Contact.A Q e z ∧ ∀ R, SameViews Q R → (R y x ↔ R e z)
    ∀ k x y z a b c, ActiveLink Q o x y z → ActiveLink Q o a b c →
      value k x a → value k y b → value k z c := by
  intro value k x y z a b c xy ab xa yb
  have sym := bare_symmetric bare
  have live := overlap_uniform_of_entry sym ret
  obtain ⟨f,h,d,ef,de,df,dh⟩ := polar_pair bare ret total zero ee a b c xa.1 yb.1 ab
  refine ⟨dh.1,polar_match bare total ret ⟨e,e,ee⟩ ?_⟩
  intro no
  apply polar_possible bare ret ee x k
  rintro ⟨u,xu⟩
  apply polar_possible bare ret ee y k
  rintro ⟨v,yv⟩
  obtain ⟨w,uv⟩ := affine_total bare live ⟨e,e,ee⟩ total zero u v
  have flip {i j p t : X} (a : value k i p) (b : value d j p)
      (c : value i k t) : value j d t :=
    ⟨c.1,fun _ r => (b.2 _ (polar_adj bare r)).trans
      (((a.2 _ (polar_adj bare r)).symm).trans (c.2 _ r))⟩
  have first := polar_first bare ret total zero ee
  have zw := first k x y z u v w xy uv xu yv
  have hw := first d e f h u v w ef uv (flip xa de xu) (flip yb df yv)
  exact no (fun R r => (zw.2 _ (polar_adj bare r)).trans
    ((hw.2 _ (polar_adj bare r)).symm.trans (dh.2 R r)))

#print axioms polar_represent
#print axioms polar_orthogonal
#print axioms polar_pair
#print axioms polar_second
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
