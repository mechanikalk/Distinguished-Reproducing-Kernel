import RHFinishMatch


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C R S T U V W H G : X → X → Prop}



/-- Equal readings of aligned inputs give equal rows if the
    reference contacts a member of their direction. -/
theorem finish_separate (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (ik : Q i k) (ia : Contact.A Q i a) (ib : Contact.A Q i b)
    (ab : Contact.Agree Q k a b) : Contact.Row Q a b := by
  have go {u v : X} (iu : Contact.A Q i u) (iv : Contact.A Q i v)
      (same : Contact.Agree Q k u v) (j : X) (uj : Q u j) : Q v j := by
    obtain ⟨t,kt,ut⟩ := reg i u k j ik uj iu
    have uv := (flat i u k j ik uj iu v).mp iv
    exact (ge_touch (frame_direction.mp uv) ut ((same t kt).mp ut) j).mp uj
  exact fun j => ⟨go ia ib ab j,go ib ia (fun t kt => (ab t kt).symm) j⟩

/-- Even if the two evaluations originally used different
    representatives of the second reading, they agree. If k cannot
    see f, k itself represents e and the second input is irrelevant. -/
theorem finish_compare (sym : ∀ x y, Q x y → Q y x)
    (flat : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∀ j, Contact.A Q x j ↔ Contact.A Q y j)
    (reg : ∀ x y t s, Q x t → Q y s → Contact.A Q x y →
    ∃ i, Contact.A Q t i ∧ Q y i)
    (target : ∀ x t, Q x t → ∃ v, Contact.A Q x v ∧ Q x v)
    (split : ∃ x y i j, Q x i ∧ Q y j ∧ ¬ ∃ t, Q x t ∧ Q y t)
    (resolve : ∀ k x, (∃ t, Contact.A Q k t ∧ Q x t) ∨
      ∃ o, (∀ t, ¬ Q o t) ∧ Contact.Agree Q k x o) (zero : Origin Q o) (ee : Q e e)
    (tag : ∀ k x a, Q k e → (RawRead Q e k x a ↔
      Contact.A Q e a ∧ Contact.Agree Q k x a))
    (law : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a u y, Q k e → CrossReading Q e f d e a u → Contact.Agree Q e y u →
      (∀ b, Contact.A Q f b → ¬ Q y b) → (Q k y ↔ Q e u))
    (test : ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k x y p q t s, Q k e → Q p e → Q q e → Contact.A Q f t → Contact.A Q f s →
      Contact.Agree Q f x y → Contact.Agree Q f p t → Contact.Agree Q f q s →
      Contact.Match Q d t e x → Contact.Match Q d p e y → Contact.Match Q d s k x →
      Contact.Match Q k y d q)
    (run : Contact.Reproduce Q e) :
    ∀ f d, (∀ t, Contact.A Q e t → ¬ Q f t) → Q d e → Q d f →
    ∀ k a b z u v w, Q k e → CrossReading Q e f k a b z →
      CrossReading Q e f d e a u → CrossReading Q e f k u b v →
      CrossReading Q e f d e z w → Contact.Row Q v w := by
  rintro f d quiet de df k a b z u v w ke
    ⟨ea,_,ez,r,x,fr,rb,xa,xr,xz⟩ ⟨_,_,eu,t,p,ft,ta,pe,pt,pu⟩
    ⟨_,_,ev,l,y,fl,lb,yu,yl,yv⟩ ⟨_,_,ew,s,q,fs,sz,qe,qs,qw⟩
  have ka := (tag k x z ke).mpr ⟨ez,xz⟩
  have kv := (tag k y v ke).mpr ⟨ev,yv⟩
  have dw := (tag d q w de).mpr ⟨ew,qw⟩
  have dp := (tag d p u de).mpr ⟨eu,pu⟩
  have dt := ((tag d t a de).mpr ⟨ea,ta⟩).2.1
  have ds := ((tag d s z de).mpr ⟨ez,sz⟩).2.1
  have ex := (tag e x a ee).mpr ⟨ea,xa⟩
  have ey := (tag e y u ee).mpr ⟨eu,yu⟩
  have same : Contact.Match Q k y d q := by
    rcases resolve f k with ⟨i,fi,ki⟩|⟨j,empty,kj⟩
    · have il := flat f i d k (sym _ _ df) (sym _ _ ki) fi
      have rl := finish_separate flat reg (sym _ _ ki) ((il r).mp fr) ((il l).mp fl)
        (fun j kj => (rb j kj).trans (lb j kj).symm)
      have xy : Contact.Agree Q f x y :=
        fun j fj => (xr j fj).trans ((rl j).trans (yl j fj).symm)
      exact test f d quiet de df k x y p q t s ke ((pe e (.inl am_refl)).mpr ee)
        ((qe e (.inl am_refl)).mpr ee) ft fs xy pt qs (raw_chain dt (raw_flip ex.2.1))
        (raw_chain dp.2.1 (raw_flip ey.2.1)) (raw_chain ds (raw_flip ka.2.1))
    have row := finish_fix sym flat reg target split resolve zero ee law quiet (sym _ _ df)
      ke (fun j fj h => empty j ((kj j fj).mp h))
    have fe (j : X) (fj : Contact.A Q f j) (ej : Q e j) :=
      reach_quiet sym flat reg (sym _ _ df) quiet fj (.inl am_refl) (sym _ _ ej)
    have left {m n : X} (en : Contact.A Q e n) (mn : Contact.Agree Q e m n) :
        Contact.Match Q k m e n :=
      ((tag k m n ke).mpr ⟨en,fun j kj => mn j ((flat k e e e ke ee (.inl (am_rev row)) j).mp kj)⟩).2.1
    have au : Contact.Agree Q f a u :=
      fun j fj => ⟨fun h => (reach_quiet sym flat reg ee fe ea fj h).elim,
        fun h => (reach_quiet sym flat reg ee fe eu fj h).elim⟩
    have ko := left ea (show Contact.Agree Q e a a from fun _ _ => Iff.rfl)
    have ku := left eu (show Contact.Agree Q e u u from fun _ _ => Iff.rfl)
    have oa := raw_chain (raw_flip (left ea xa)) ka.2.1
    have out := test f d quiet de df k a u p q t s ke
      ((pe e (.inl am_refl)).mpr ee) ((qe e (.inl am_refl)).mpr ee)
      ft fs au pt qs dt dp.2.1 (raw_chain ds (raw_flip (raw_chain ko oa)))
    exact raw_chain (left eu yu) (raw_chain (raw_flip ku) out)
  exact raw_unique sym ee run kv (raw_of_match sym ee run ew (raw_chain same dw.2.1))

#print axioms finish_separate
#print axioms finish_compare
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
