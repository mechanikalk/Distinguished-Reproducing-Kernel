import RHQuarterEnergy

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

variable {g h : X}
variable {I H : X → Prop}

/-- Append the norm of a new row to the accumulated sum. -/
def QuarterNext (Q : X → X → Prop) (e o : X) (H : X → Prop) (d x y t : X) :=
  ∃ a b, H a ∧ QuarterEdge Q e o d x y b ∧ IntrinsicSum Q a b t

/-- An open string of any positive number of scalar coordinates. I
    records all coordinates visited, including the initial x and final y.
    H computes the sum of all open-row energies, counting each visit. -/
def QuarterPath (Q : X → X → Prop) (e o x y : X) (I H : X → Prop) :=
  Aligned Q e x ∧
  ∀ C : X → (X → Prop) → (X → Prop) → Prop,
    C x (fun a => a = x) (fun a => a = o) →
    (∀ u S F d v, C u S F → am_star Q e o d d → Aligned Q e v →
      C v (fun a => S a ∨ a = v) (QuarterNext Q e o F d u v)) →
    C y I H

/-- The closure uses the same first coordinate x, turned by i. -/
def QuarterClosed (Q : X → X → Prop) (e o i h x y : X) (H : X → Prop) (t : X) :=
  ∃ u, am_mul Q e o i x u ∧ QuarterNext Q e o H h y u t

theorem quarter_begin (rx : Aligned Q e x) :
    QuarterPath Q e o x x (fun a => a = x) (fun a => a = o) :=
  ⟨rx,fun _ start _ => start⟩

theorem quarter_next (path : QuarterPath Q e o x y I H)
    (dd : am_star Q e o d d) (rz : Aligned Q e z) :
    QuarterPath Q e o x z (fun a => I a ∨ a = z) (QuarterNext Q e o H d y z) :=
  ⟨path.1,fun C first step => step _ _ _ _ _ (path.2 C first step) dd rz⟩

theorem quarter_next_total (w : rw_marked Q e o f M D P)
    (acc : ∃ a, H a) (dd : am_star Q e o d d)
    (rx : Aligned Q e x) (ry : Aligned Q e y) :
    ∃ t, QuarterNext Q e o H d x y t := by
  obtain ⟨a,ha⟩ := acc
  obtain ⟨b,hb⟩ := quarter_edge_total w dd rx ry
  obtain ⟨t,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨t,a,b,ha,hb,ab⟩

theorem quarter_path_total (w : rw_marked Q e o f M D P)
    (path : QuarterPath Q e o x y I H) :
    I x ∧ I y ∧ Aligned Q e y ∧ ∃ a, H a := by
  refine path.2 (fun u S F => S x ∧ S u ∧ Aligned Q e u ∧ ∃ a, F a)
    ⟨rfl,rfl,path.1,o,rfl⟩ ?_
  rintro u S F d v ⟨sx,_,ru,acc⟩ dd rv
  exact ⟨.inl sx,.inr rfl,rv,quarter_next_total w acc dd ru rv⟩

theorem quarter_closed_total (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i) (hh : am_star Q e o h h) (path : QuarterPath Q e o x y I H) :
    ∃ t, QuarterClosed Q e o i h x y H t := by
  obtain ⟨_,_,ry,acc⟩ := quarter_path_total w path
  obtain ⟨u,ix,_⟩ := am_total w (turn_axis w hi) x
  obtain ⟨t,ht⟩ := quarter_next_total w acc hh ry (am_closed w ix path.1)
  exact ⟨t,u,ix,ht⟩

/-- A zero open sum makes every visited coordinate a real multiple
    of x, including those before a vanishing row coefficient. -/
theorem quarter_path_energy (w : rw_marked Q e o f M D P)
    (path : QuarterPath Q e o x y I H) (acc : H t) :
    ro_real_square Q e o t ∧
      ((∀ a, I a → SameRow Q a o) → SameRow Q t o) ∧
      (SameRow Q t o → ∀ a, I a → ∃ p, am_star Q e o p p ∧ am_mul Q e o p x a) := by
  refine (path.2 (fun u S F => S u ∧
    ∀ b, F b → ro_real_square Q e o b ∧
      ((∀ a, S a → SameRow Q a o) → SameRow Q b o) ∧
      (SameRow Q b o → ∀ a, S a → ∃ p, am_star Q e o p p ∧ am_mul Q e o p x a)) ?_ ?_).2 t acc
  · refine ⟨rfl,?_⟩
    intro b bo
    subst b
    refine ⟨ro_zero,fun _ => am_refl,?_⟩
    intro _ a ax
    subst a
    exact ⟨e,am_star_one,am_one_left⟩
  rintro u S F d v ⟨su,ih⟩ dd _
  refine ⟨.inr rfl,?_⟩
  rintro b ⟨c,g,hc,edge,cg⟩
  obtain ⟨pc,empty,prop⟩ := ih c hc
  have pg := quarter_edge_square w edge
  refine ⟨ro_add w pc pg cg,?_,?_⟩
  · intro all
    have go := quarter_edge_zero w edge (all u (.inl su)) (all v (.inr rfl))
    exact am_trans (am_rev ((rc_add_zero w go).mp cg)) (empty (fun a ha => all a (.inl ha)))
  intro bo a member
  obtain ⟨co,go⟩ := ro_proper w pc pg ((ag_rows w am_refl am_refl bo).mp cg)
  rcases member with sa|av
  · exact prop co a sa
  subst a
  obtain ⟨r,rr,rx⟩ := prop co u su
  exact quarter_propagate w dd rr rx edge go

/-- The closed sum is nonnegative. If it vanishes, the turn sends x
    to a real multiple of x, forcing x and every coordinate to vanish. -/
theorem quarter_closed (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (hi : Turn Q e o i) (hh : am_star Q e o h h) (path : QuarterPath Q e o x y I H)
    (closed : QuarterClosed Q e o i h x y H t) :
    ro_real_square Q e o t ∧ (t = o ↔ ∀ a, I a → a = o) := by
  obtain ⟨u,ix,b,c,hb,edge,bc⟩ := closed
  obtain ⟨pb,empty,prop⟩ := quarter_path_energy w path hb
  have pc := quarter_edge_square w edge
  obtain ⟨sx,sy,_⟩ := quarter_path_total w path
  refine ⟨ro_add w pb pc bc,?_,?_⟩
  · intro eq a ha
    obtain ⟨bo,co⟩ := ro_proper w pb pc (eq ▸ bc)
    obtain ⟨r,rr,rx⟩ := prop bo y sy
    obtain ⟨p,pp,px⟩ := quarter_propagate w hh rr rx edge co
    have xo := quarter_separate w hi pp px ix
    obtain ⟨_,_,ax⟩ := prop bo a ha
    exact pin (rw_exact pin (am_null w)) ((am_zero w ax).mpr (.inr xo))
  intro all
  have rows (a : X) (ha : I a) : SameRow Q a o := by
    have eq := all a ha
    subst a
    exact am_refl
  have co := quarter_edge_zero w edge (rows y sy) ((am_zero w ix).mpr (.inr (rows x sx)))
  exact pin (rw_exact pin (am_null w)) (am_trans (am_rev ((rc_add_zero w co).mp bc)) (empty rows))

#print axioms QuarterNext
#print axioms QuarterPath
#print axioms QuarterClosed
#print axioms quarter_begin
#print axioms quarter_next
#print axioms quarter_next_total
#print axioms quarter_path_total
#print axioms quarter_closed_total
#print axioms quarter_path_energy
#print axioms quarter_closed
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
