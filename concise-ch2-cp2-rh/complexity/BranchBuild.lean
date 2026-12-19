import BranchDirection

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

/-- The formula is an actual table-valued operation. Each entry is
    written directly by multiplication followed by a contact in Q.
    No accepting table is quantified over in the operation. -/
theorem branch_build (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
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
    ∀ I, root (Links K) I → ∀ R, SameViews Q R →
      root R (build I R) ∧ good (build I R) ∧
      (∃ i x a, row I i ∧ row R x ∧ compute i x a) ∧
      ∀ i x a, row I i → row R x → compute i x a → row (build I R) a := by
  intro root fixed hit good row compute run build I hI R r
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,ei,_⟩ := branch_scale w hI.1
  have compact := views_congr (views_product w.1 hI.1 hI.1) hI.2
  have ii := (branch_root_scale w ee compact
    ((face e n).mp en) hI.1 ei).mp hI.2
  obtain ⟨x,ex,_⟩ := branch_scale w r
  obtain ⟨ax,live,_⟩ := branch_action w ee r ex
  obtain ⟨a,out⟩ := branch_normalize w ax live (ad_axis w ii)
  obtain ⟨aa,safe⟩ := branch_normalized_square w en ii ax live out
  have same {j y b : X} (ej : row I j) (ey : row R y) (c : compute j y b) :
      SameRow Q a b :=
    (branch_direction w live (fun k => (ex k).symm.trans (ey k)) out c).mpr
      (.inl (fun k => (ei k).symm.trans (ej k)))
  have nz : ¬ SameRow Q a o := fun z => live ((am_zero w aa).mpr (.inl z))
  obtain ⟨H,J,pair,unit⟩ := (ra_axis w (ad_axis w aa)).resolve_left nz
  obtain ⟨T,s,map,_⟩ := views_table w.1 (repeat_paired.mpr pair)
  have ea := map e a unit
  have act := (branch_action w ee s ea).2.2
  have tab (u v : X) : T u v ↔ build I R u v := by
    constructor
    · intro cell
      obtain ⟨z,az,_⟩ := am_total w (ad_axis w aa) u
      exact ⟨i,ei,x,a,z,ex,out,az,((act u z).mpr az v).mp cell⟩
    rintro ⟨j,ej,y,b,z,ey,c,bz,cell⟩
    have az := am_move w bz (am_rev (same ej ey c)) am_refl am_refl
    exact ((act u z).mpr az v).mpr cell
  have p := views_congr s tab
  have eb : row (build I R) a := fun j => (tab e j).symm.trans (ea j)
  refine ⟨⟨p,(branch_root_scale w ee r ex p eb).mpr aa⟩,?_,⟨i,x,a,ei,ex,out⟩,?_⟩
  · intro h
    exact (branch_hit w ee p eb).mpr (safe ((branch_symmetric w ee p eb).mp h))
  intro j y b ej ey c k
  exact (eb k).trans (same ej ey c k)

/-- Changing the turn matters precisely on the symmetric inputs without
    contact. The two input tables may be different presentations. -/
theorem branch_agree (w : rw_marked Q e o f M D P) (ee : Q e e)
    (face : ∀ t u, IntrinsicSum Q t u o ↔ ∀ x, Links K t x ↔ Q u x) :
    let root := fun (R T : X → X → Prop) =>
      SameViews Q T ∧ ∀ i j, ReadThrough Q T T i j ↔ R i j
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
    ∀ I J, root (Links K) I → root (Links K) J →
      ∀ R S, SameViews Q R → SameViews Q S → (∀ u v, R u v ↔ S u v) →
        ((∀ u v, build I R u v ↔ build J S u v) ↔ (∀ u v, I u v ↔ J u v) ∨ good R) := by
  intro root fixed hit good row compute run build I J hI hJ R S r s rs
  obtain ⟨p,_,⟨i,x,a,ei,ex,l⟩,act⟩ := branch_build w ee face I hI R r
  obtain ⟨q,_,⟨j,y,b,ej,ey,h⟩,act'⟩ := branch_build w ee face J hJ S s
  have ab := branch_same_scale w p.1 q.1 (act _ _ _ ei ex l) (act' _ _ _ ej ey h)
  have ij := branch_same_scale w hI.1 hJ.1 ei ej
  have xy := (branch_same_scale w r s ex ey).mp rs
  have eq := branch_direction w (branch_action w ee r ex).2.1 xy l h
  have fwd := branch_symmetric w ee r ex
  have back := branch_hit w ee r ex
  refine ab.trans (eq.trans ?_)
  constructor
  · rintro (two|ok)
    · exact .inl (ij.mpr two)
    exact .inr (fun g => back.mpr (ok (fwd.mp g)))
  rintro (two|ok)
  · exact .inl (ij.mp two)
  exact .inr (fun g => back.mp (ok (fwd.mpr g)))

#print axioms branch_build
#print axioms branch_agree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
