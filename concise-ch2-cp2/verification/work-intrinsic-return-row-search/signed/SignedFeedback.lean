import SignedRebuildInput

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

variable {Z : X → X → X → X → Prop}
variable {I J : X → Prop} {a' b' c' d' u' v' x' y' z' : X}

/-- Compare two increments of the same response, using the same
    direction y. No scale, product, area or exponent is supplied. -/
def hs_exchange (Q : X → X → Prop) (Z : X → X → X → X → Prop) (y v u a b : X) :=
  ∃ i j d, Z a y u i ∧ Z b y v j ∧ IntrinsicSum Q u d i ∧ IntrinsicSum Q v d j

/-- Run the response on a point while intersecting contact rows.
    The strict cut and the actual displacement share a single step. -/
def hs_follow (Q : X → X → Prop) (e o : X) (R : X → X → Prop)
    (v : X) (I : X → Prop) (d u : X) :=
  ∀ W : (X → Prop) → X → X → Prop,
    (∀ a, SameRow Q a o → W (fun _ => True) a v) →
    (∀ A B i j s t, W A i s → rd_cut Q A B → IntrinsicSum Q i e j → R s t → W B j t) →
    W I d u

/-- Start at any contact with y. At the greatest attainable cut
    depth match the final increment to the initial one. A blank
    direction has no contact, and its transfer is the identity. -/
def hs_feedback (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop) (x y a b : X) :=
  (Origin Q y ∧ SameRow Q a b) ∨
    ∃ v I d u, Q v y ∧ hs_follow Q e o (Z x y) v I d u ∧ rd_terminal Q e o d ∧
      hs_exchange Q Z y v u a b

theorem hs_follow_exists (total : ∀ s, ∃ t, R s t) (depth : rd_depth Q e o I d) (v : X) :
    ∃ u, hs_follow Q e o R v I d u := by
  refine depth (fun A a => ∃ b, hs_follow Q e o R v A a b) ?_ ?_
  · intro a ao
    exact ⟨v,fun _ start _ => start a ao⟩
  rintro A B i j ⟨s,run⟩ cut ij
  obtain ⟨t,st⟩ := total s
  exact ⟨t,fun W start step => step A B i j s t (run W start step) cut ij st⟩

theorem hs_follow_depth (h : hs_follow Q e o R v I d u) : rd_depth Q e o I d :=
  h (fun A i _ => rd_depth Q e o A i) (fun _ a => rd_seed a)
    (fun _ _ _ _ _ _ p cut s _ => rd_step p cut s)

theorem hs_follow_terminal (w : rw_marked Q e o f M D P) (total : ∀ s, ∃ t, R s t) (v : X) :
    ∃ I d u, hs_follow Q e o R v I d u ∧ rd_terminal Q e o d := by
  obtain ⟨a,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  have end' : rd_terminal Q e o b := (rd_terminal_iff w ee ae).mpr am_refl
  obtain ⟨A,depth⟩ := end'.1
  obtain ⟨u,h⟩ := hs_follow_exists total depth v
  exact ⟨A,b,u,h,end'⟩

/-- A raw response can have a scale r. Every increment is r
    times the corresponding unscaled increment, including at zero. -/
theorem hs_scaled_increment (w : rw_marked Q e o f M D P)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (h : Z a y u i) (uy : ap_value Q e o u y c)
    (ca : am_mul Q e o c a l) (rl : am_mul Q e o r l t) :
    IntrinsicSum Q u t i := by
  have ra := am_star_axis w rr
  obtain ⟨b,rb,_⟩ := am_total w ra a
  obtain ⟨g,rg,_⟩ := am_total w ra c
  have cb := az_exchange w rg (aq_comm w rg uy.1) ca rb rl
  obtain ⟨c',l',v,m,s⟩ := move rb h
  exact (ag_rows w am_refl (am_congr w m cb (ap_unique w v uy) am_refl) am_refl).mp s

theorem hs_exchange_scaled (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rr : am_star Q e o r r) (uy : ap_value Q e o u y c) (vy : ap_value Q e o v y g)
    (ca : am_mul Q e o c a l) (gb : am_mul Q e o g b k) :
    hs_exchange Q Z y v u a b ↔ SameRow Q r o ∨ SameRow Q l k := by
  obtain ⟨s,rl,_⟩ := am_total w (am_star_axis w rr) l
  obtain ⟨t,rk,_⟩ := am_total w (am_star_axis w rr) k
  constructor
  · rintro ⟨i,j,d,h,z,ud,vd⟩
    have sd := (an_group w).cancel (hs_scaled_increment w move rr h uy ca rl) ud am_refl
    have dt := (an_group w).cancel vd (hs_scaled_increment w move rr z vy gb rk) am_refl
    rcases hs_row_cases w r o with ro|nz
    · exact .inl ro
    exact .inr ((am_cancel w nz rl rk).mpr (am_trans sd dt))
  intro eq
  have st : SameRow Q s t := eq.elim
    (fun ro => am_trans ((am_zero w rl).mpr (.inl ro)) (am_rev ((am_zero w rk).mpr (.inl ro))))
    (am_congr w rl rk am_refl)
  obtain ⟨i,h⟩ := p.1 a y u
  obtain ⟨j,z⟩ := p.1 b y v
  exact ⟨i,j,s,h,z,hs_scaled_increment w move rr h uy ca rl,
    (ag_rows w am_refl st am_refl).mpr (hs_scaled_increment w move rr z vy gb rk)⟩

#print axioms hs_exchange
#print axioms hs_follow
#print axioms hs_feedback
#print axioms hs_follow_exists
#print axioms hs_follow_depth
#print axioms hs_follow_terminal
#print axioms hs_scaled_increment
#print axioms hs_exchange_scaled
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
