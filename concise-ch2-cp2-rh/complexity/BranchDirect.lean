import BranchBuild

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin)

variable {X : Type} {Q M D P R S T : X → X → Prop}
variable {K L : X → X → X → Prop} {e o f a b c d n t u v x y z : X}

/-- Erase the orientation by putting the blank row in its place.
    The result either agrees entry for entry or is entirely blank. -/
theorem branch_direct (w : rw_marked Q e o f M D P) (ee : Q e e) :
    let fixed := fun T : X → X → Prop => ∀ i j, T i j ↔ T j i
    let hit := fun T : X → X → Prop => ∃ z, T z z
    let good := fun U => fixed U → hit U
    let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
    let compute := fun i x a =>
      (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
        IntrinsicSum Q x r y ∧
        ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
         (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
           ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y)))
    let run := fun i R u v =>
      ∃ x a z, row R x ∧ compute i x a ∧ am_mul Q e o a u z ∧ Q z v
    let build := fun I R u v => ∃ i, row I i ∧ run i R u v
    let next := run o
    ∀ I, SameViews Q I → ∀ R, SameViews Q R →
      ∀ u v, next R u v ↔ good R ∧ build I R u v := by
  intro fixed hit good row compute run build next I hI R r u v
  have test {x b p y : X} (ex : row R x) (xx : ap_value Q e o x x b)
      (hp : ro_positive Q e o p) (pp : am_mul Q e o p p b) (xp : IntrinsicSum Q x p y) :
      (¬ SameRow Q y o) ↔ good R := by
    have crit := branch_regular w (branch_action w ee r ex).2.1 xx hp pp xp
    have sym := branch_symmetric w ee r ex
    have diag := branch_hit w ee r ex
    exact crit.trans ⟨fun h hs => diag.mpr (h (sym.mp hs)),fun g h => diag.mp (g (sym.mpr h))⟩
  constructor
  · rintro ⟨x,a,z,ex,⟨b,p,y,xx,hp,pp,xp,side⟩,az,zv⟩
    rcases side with ⟨_,s,_,_,os⟩|other
    · have ao := (am_zero w os).mpr (.inl am_refl)
      have zo := (am_zero w az).mpr (.inl ao)
      exact (ra_origin w v ((zo v).mp zv)).elim
    obtain ⟨i,ei,_⟩ := branch_scale w hI
    exact ⟨(test ex xx hp pp xp).mp other.1,
      i,ei,x,a,z,ex,⟨b,p,y,xx,hp,pp,xp,.inr other⟩,az,zv⟩
  rintro ⟨ok,i,_,x,a,z,ex,⟨b,p,y,xx,hp,pp,xp,side⟩,az,zv⟩
  rcases side with ⟨yo,_⟩|other
  · exact ((test ex xx hp pp xp).mpr ok yo).elim
  exact ⟨x,a,z,ex,⟨b,p,y,xx,hp,pp,xp,.inr other⟩,az,zv⟩

/-- The output at the compact contact table is the chosen turn. -/
theorem branch_reproduce (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
    let row := fun (U : X → X → Prop) a => ∀ j, U e j ↔ Q a j
    let compute := fun i x a =>
      (∃ b r y, ap_value Q e o x x b ∧ ro_positive Q e o r ∧ am_mul Q e o r r b ∧
        IntrinsicSum Q x r y ∧
        ((SameRow Q y o ∧ ∃ s, ro_positive Q e o s ∧ am_mul Q e o s s r ∧ am_mul Q e o i s a) ∨
         (¬ SameRow Q y o ∧ ∃ z p d, am_star Q e o y z ∧ IntrinsicSum Q y z p ∧
           ro_positive Q e o d ∧ am_mul Q e o d d p ∧ am_mul Q e o a d y)))
    let run := fun i R u v =>
      ∃ x a z, row R x ∧ compute i x a ∧ am_mul Q e o a u z ∧ Q z v
    let build := fun I R u v => ∃ i, row I i ∧ run i R u v
    ∀ I, root (Links K) I → ∀ u v, build I (Links K) u v ↔ I u v := by
  intro root row compute run build I hI
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,ei,_⟩ := branch_scale w hI.1
  have c := branch_turn_normal w en (branch_action w ee hI.1 ei).1
  have s := views_congr (views_product w.1 hI.1 hI.1) hI.2
  obtain ⟨p,_,_,act⟩ := branch_build w ee face I hI (Links K) s
  exact (branch_same_scale w p.1 hI.1 (act i n i ei ((face e n).mp en) c) ei).mpr am_refl

#print axioms branch_direct
#print axioms branch_reproduce
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
