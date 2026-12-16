import SignedProducts

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- The unsigned normalized closed product. Its order matters. -/
def hs_omega (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) :=
  hs_ratio Q e o
    (hs_times Q e o (hs_times Q e o (hs_form Q e o sign A B) (hs_form Q e o sign B C))
      (hs_form Q e o sign C A))
    (hs_times Q e o (hs_times Q e o (hs_form Q e o sign A A) (hs_form Q e o sign B B))
      (hs_form Q e o sign C C))

def hs_cross (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C E : X × X) :=
  hs_ratio Q e o
    (hs_times Q e o (hs_form Q e o sign A C) (hs_form Q e o sign B E))
    (hs_times Q e o (hs_form Q e o sign A E) (hs_form Q e o sign B C))

theorem hs_omega_domain (w : rw_marked Q e o f M D P) (ra : Aligned Q e A.1)
    (rb : Aligned Q e B.1) (rc : Aligned Q e C.1) :
    hs_value Q e (hs_omega Q e o sign A B C) ↔
      (¬ hs_form Q e o sign A A o) ∧ (¬ hs_form Q e o sign B B o) ∧
        ¬ hs_form Q e o sign C C o := by
  constructor
  · rintro ⟨_,⟨_,_,_,⟨_,_,⟨_,_,aa,bb,ij⟩,cc,pk⟩,n,_⟩,_⟩
    have np := fun h => n ((am_zero w pk).mpr (.inl h))
    exact ⟨fun h => np ((am_zero w ij).mpr (.inl (hs_unique w aa h))),
      fun h => np ((am_zero w ij).mpr (.inr (hs_unique w bb h))),
      fun h => n ((am_zero w pk).mpr (.inr (hs_unique w cc h)))⟩
  rintro ⟨na,nb,nc⟩
  exact hs_ratio_value w
    (hs_times_value w (hs_times_value w (hs_form_value w sign (A := A) (B := B) ra rb) (hs_form_value w sign (A := B) (B := C) rb rc)) (hs_form_value w sign (A := C) (B := A) rc ra))
    (hs_times_value w (hs_times_value w (hs_form_value w sign (A := A) (B := A) ra ra) (hs_form_value w sign (A := B) (B := B) rb rb)) (hs_form_value w sign (A := C) (B := C) rc rc))
    (hs_times_live w (hs_times_live w (hs_form_live w na) (hs_form_live w nb)) (hs_form_live w nc))

theorem hs_cross_domain (w : rw_marked Q e o f M D P) (ra : Aligned Q e A.1)
    (rb : Aligned Q e B.1) (rc : Aligned Q e C.1) (re : Aligned Q e E.1) :
    hs_value Q e (hs_cross Q e o sign A B C E) ↔
      (¬ hs_form Q e o sign A E o) ∧ ¬ hs_form Q e o sign B C o := by
  constructor
  · rintro ⟨_,⟨_,_,_,⟨_,_,ae,bc,ij⟩,n,_⟩,_⟩
    exact ⟨fun h => n ((am_zero w ij).mpr (.inl (hs_unique w ae h))),
      fun h => n ((am_zero w ij).mpr (.inr (hs_unique w bc h)))⟩
  rintro ⟨na,nb⟩
  exact hs_ratio_value w
    (hs_times_value w (hs_form_value w sign (A := A) (B := C) ra rc) (hs_form_value w sign (A := B) (B := E) rb re))
    (hs_times_value w (hs_form_value w sign (A := A) (B := E) ra re) (hs_form_value w sign (A := B) (B := C) rb rc))
    (hs_times_live w (hs_form_live w na) (hs_form_live w nb))

theorem hs_cross_valid (w : rw_marked Q e o f M D P)
    (h : hs_cross Q e o sign A B C E r) : hs_value Q e (hs_cross Q e o sign A B C E) := by
  obtain ⟨_,_,_,⟨_,_,ae,bc,ij⟩,n,_⟩ := h
  apply (hs_cross_domain w (A := A) (B := B) (C := C) (E := E) (sign := sign)
    (hs_args w ae).1 (hs_args w bc).1 (hs_args w bc).2 (hs_args w ae).2).mpr
  exact ⟨fun g => n ((am_zero w ij).mpr (.inl (hs_unique w ae g))),
    fun g => n ((am_zero w ij).mpr (.inr (hs_unique w bc g)))⟩

theorem hs_omega_star (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (au : R A U) (bv : R B V) (cw : R C W) :
    hs_conjugates Q e o (hs_omega Q e o sign A B C) (hs_omega Q e o sign U V W) :=
  hs_ratio_star w
    (hs_times_star w (hs_times_star w (hs_form_star w law au bv) (hs_form_star w law bv cw))
      (hs_form_star w law cw au))
    (hs_times_star w (hs_times_star w (hs_form_star w law au au) (hs_form_star w law bv bv))
      (hs_form_star w law cw cw))

theorem hs_cross_star (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (au : R A U) (bv : R B V) (cw : R C W) (ez : R E Z) :
    hs_conjugates Q e o (hs_cross Q e o sign A B C E) (hs_cross Q e o sign U V W Z) :=
  hs_ratio_star w
    (hs_times_star w (hs_form_star w law au cw) (hs_form_star w law bv ez))
    (hs_times_star w (hs_form_star w law au ez) (hs_form_star w law bv cw))

/-- A witnessed reading suffices for validity, including all three leading
    coordinates. No domain premise is needed to iterate a witnessed orbit. -/
theorem hs_omega_valid (w : rw_marked Q e o f M D P)
    (h : hs_omega Q e o sign A B C r) : hs_value Q e (hs_omega Q e o sign A B C) := by
  obtain ⟨_,_,_,⟨_,_,⟨_,_,aa,bb,ij⟩,cc,pk⟩,n,_⟩ := h
  have np := fun h => n ((am_zero w pk).mpr (.inl h))
  apply (hs_omega_domain w (A := A) (B := B) (C := C) (sign := sign)
    (hs_args w aa).1 (hs_args w bb).1 (hs_args w cc).1).mpr
  exact ⟨fun h => np ((am_zero w ij).mpr (.inl (hs_unique w aa h))),
    fun h => np ((am_zero w ij).mpr (.inr (hs_unique w bb h))),
    fun h => n ((am_zero w pk).mpr (.inr (hs_unique w cc h)))⟩

/-- The observed values have period at most two. This does not require the
    map on points to have period two. Both rows occur already at 0 and 1. -/
theorem hs_omega_orbit (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    {a' b' c' : Nat → X × X}
    (ha : ∀ n, R (a' n) (a' (n+1))) (hb : ∀ n, R (b' n) (b' (n+1)))
    (hc : ∀ n, R (c' n) (c' (n+1)))
    (h : hs_omega Q e o sign (a' 0) (b' 0) (c' 0) r) :
    ∃ s, am_star Q e o r s ∧ hs_omega Q e o sign (a' 1) (b' 1) (c' 1) s ∧
      (∀ n, hs_value Q e (hs_omega Q e o sign (a' n) (b' n) (c' n))) ∧
      ∀ t, (∃ n v, hs_omega Q e o sign (a' n) (b' n) (c' n) v ∧ SameRow Q v t) ↔
        SameRow Q r t ∨ SameRow Q s t := by
  have step (n : Nat) := hs_omega_star w law (ha n) (hb n) (hc n)
  obtain ⟨s,g,rs⟩ := step 0 r h
  have cases' (n : Nat) : ∃ v, hs_omega Q e o sign (a' n) (b' n) (c' n) v ∧
      (SameRow Q r v ∨ SameRow Q s v) := by
    induction n with
    | zero => exact ⟨r,h,.inl am_refl⟩
    | succ n ih =>
      obtain ⟨v,hv,eq⟩ := ih
      obtain ⟨u,hu,vu⟩ := step n v hv
      exact ⟨u,hu,eq.elim (fun z' => .inr (am_star_congr w rs vu z'))
        (fun z' => .inl (am_star_congr w (am_star_rev w rs) vu z'))⟩
  refine ⟨s,rs,g,?_,?_⟩
  · intro n
    obtain ⟨_,hv,_⟩ := cases' n
    exact hs_omega_valid w hv
  intro t
  constructor
  · rintro ⟨n,v,hv,vt⟩
    obtain ⟨u,hu,eq⟩ := cases' n
    have ut := am_trans (hs_value_unique (hs_omega_valid w hu) hu hv) vt
    exact eq.elim (fun z' => .inl (am_trans z' ut)) (fun z' => .inr (am_trans z' ut))
  exact fun hit => hit.elim (fun z' => ⟨0,r,h,z'⟩) (fun z' => ⟨1,s,g,z'⟩)

#print axioms hs_omega
#print axioms hs_cross
#print axioms hs_omega_domain
#print axioms hs_cross_domain
#print axioms hs_cross_valid
#print axioms hs_omega_star
#print axioms hs_cross_star
#print axioms hs_omega_valid
#print axioms hs_omega_orbit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
