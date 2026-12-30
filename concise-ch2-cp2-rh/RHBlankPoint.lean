import RHBlankMarks
import RHBlankDirection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {H G A B U V R S N T : X → X → Prop}


/-- Restrict to the diagonal and the order with the blank as the
    direction of comparison. -/
theorem blank_pre (share : ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  intro k x h
  exact share k x (h.elim (fun a => .inl a) (fun z => .inr (.inl z)))

/-- The equality on the diagonal and the two orders with a blank
    restricts the full common-output equality. On these pairs (4)
    is automatic. -/
theorem blank_restrict (share : ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) :
    ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  intro k x h
  have a : Contact.A Q k x := by
    rcases h with rfl|z|z
    · exact .inl (fun _ => Iff.rfl)
    · exact .inr (fun ⟨t,kt,_⟩ => z t kt)
    · exact .inr (fun ⟨t,_,xt⟩ => z t xt)
  exact ⟨fun same => (share k x).mp ⟨a,same⟩,fun hit => ((share k x).mpr hit).2⟩

/-- Point recognition is already available on the restricted test,
    before the marks are proved perpendicular. -/
theorem blank_point (zero : Origin Q o) (share : ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ k x, Contact.Row Q x k ↔ Contact.A Q k x ∧ Contact.Agree Q k x k := by
  exact blank_recognize (R := TestAt Q f e) zero
    (fun k => (share k o (.inr (.inr zero))).mp)
    (fun k => (share o k (.inr (.inl zero))).mpr)

/-- Once the motion exists, the output tests determine the entire
    common-output relation. The full set of comparisons follows
    from the diagonal and the two orders with a blank. -/
theorem blank_complete (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (share : ∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) :
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u := by
  obtain ⟨run,o,zero⟩ := blank_start sym loop roots eq (blank_pre share)
  obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq (blank_pre share)
  have one : ∀ x, ∃ u, TurnAt Q f e x u := by
    intro x
    obtain ⟨u,xu⟩ := blank_total (blank_pre share) x
    exact ⟨u,(test x u).mp xu⟩
  intro k x
  apply ((blank_point zero share k x).symm.trans
    (spin_same sym loop run ff fe eq one x k)).trans
  exact ⟨fun ⟨u,xu,ku⟩ => ⟨u,blank_forget xu,blank_forget ku⟩,
    fun ⟨u,xu,ku⟩ => ⟨u,(test x u).mp xu,(test k u).mp ku⟩⟩

/-- Even when the last blank test fails, every answer of the shorter
    test is an answer of the earlier one, given the earlier totality. -/
theorem blank_convert (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u)
    (xu : TestAt Q f e x u) : TurnAt Q f e x u := by
  have reach := spin_reach sym loop run ff fe eq one
  refine ⟨xu.1,?_,xu.2⟩
  intro quiet t ft xt
  obtain ⟨_,_,p,h⟩ := (reach t (frame_direction.mpr (rw_align ft))).resolve_left
    (fun z => z x (sym _ _ xt))
  exact blank_unseen sym loop ff fe xu quiet _ _ t (repeat_paired.mpr p) h (sym _ _ xt)

/-- Common output of the shorter test is exactly equality of rows.
    No hypothesis relating an arbitrary point to the blank is needed. -/
theorem blank_same (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) (x k : X) :
    Contact.Row Q x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u := by
  apply (spin_same sym loop run ff fe eq one x k).trans
  exact ⟨fun ⟨u,xu,ku⟩ => ⟨u,blank_forget xu,blank_forget ku⟩,
    fun ⟨u,xu,ku⟩ => ⟨u,blank_convert sym loop run ff fe eq one xu,
      blank_convert sym loop run ff fe eq one ku⟩⟩

/-- Recover the diagonal and the order with a blank direction
    independently of point recognition. -/
theorem blank_before (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (one : ∀ x, ∃ u, TurnAt Q f e x u) :
    ∀ k x, x = k ∨ Origin Q k →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u) := by
  intro k x h
  refine Iff.trans ?_ (blank_same sym loop run ff fe eq one x k)
  constructor
  · intro same
    rcases h with rfl|z
    · exact fun _ => Iff.rfl
    exact fun t => same t (.inr (fun ⟨a,ka,_⟩ => z a ka))
  exact fun row t _ => row t

/-- The earlier conditions force the shorter test in the opposite direction. -/
theorem blank_reverse (sym : ∀ x y, Q x y → Q y x) (loop : Q e e)
    (run : Contact.Reproduce Q e) (ff : Q f f) (fe : sx_quiet Q f e)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v)
    (h : ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) :
    ∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u := by
  have one := spin_reflexive (fun k x a b => (h k x).mp ⟨a,b⟩)
  intro k x
  exact (h k x).trans ((spin_same sym loop run ff fe eq one x k).symm.trans
    (blank_same sym loop run ff fe eq one x k))

/-- The old and new criteria agree at fixed marks. This eliminates
    both the marked perpendicularity input and the reflection clause. -/
theorem blank_fixed (sym : ∀ x y, Q x y → Q y x) (loop : Q e e) (ff : Q f f)
    (roots : ∀ a, Contact.A Q e a ↔ Origin Q a ∨
      ∃ H G u, Contact.Paired Q H G ∧ H e u ∧ H u a)
    (eq : ∀ k x y, Contact.Agree Q k x y ↔
      ∃ u, LocalStep Q e f x u ∧ ∀ v, LocalStep Q e f y v → Contact.Agree Q k u v) :
    (∀ k x, x = k ∨ Origin Q k ∨ Origin Q x →
      (Contact.Agree Q k x k ↔ ∃ u, TestAt Q f e x u ∧ TestAt Q f e k u)) ↔ sx_quiet Q f e ∧
    (∀ k x, (Contact.A Q k x ∧ Contact.Agree Q k x k) ↔
      ∃ u, TurnAt Q f e x u ∧ TurnAt Q f e k u) := by
  constructor
  · intro share
    obtain ⟨fe,test⟩ := blank_restore sym loop ff roots eq (blank_pre share)
    have full := blank_complete sym loop ff roots eq share
    refine ⟨fe,fun k x => (full k x).trans ?_⟩
    exact ⟨fun ⟨u,xu,ku⟩ => ⟨u,(test x u).mp xu,(test k u).mp ku⟩,
      fun ⟨u,xu,ku⟩ => ⟨u,blank_forget xu,blank_forget ku⟩⟩
  rintro ⟨fe,h⟩
  have off : ¬ ∀ t, Contact.A Q e t := fun all =>
    (spin_quiet sym).mp fe e (local_incidence (all f)) loop
  have run := (lift_square sym loop off).mpr roots
  exact blank_restrict (blank_reverse sym loop run ff fe eq h)

#print axioms blank_pre
#print axioms blank_restrict
#print axioms blank_point
#print axioms blank_complete
#print axioms blank_convert
#print axioms blank_same
#print axioms blank_before
#print axioms blank_reverse
#print axioms blank_fixed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
