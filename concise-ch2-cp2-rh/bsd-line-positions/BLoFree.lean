import BLoExact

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {E₀ : X → Prop}


/-- A strict descent cannot be obtained just by retaining old rows
    and changing representatives of the new row. At the first line
    leaving the new row, one input is x and the other is old or x. -/
theorem blo_free (w : rw_marked Q e o f M D P)
    (closed : BUClosed Q e o A B C) (pt : BULive Q e o A B x)
    (free : BUFree Q e o A B C x) :
    ∃ y z, (C y ∨ SameRow Q x y) ∧ ¬ SameRow Q x z ∧ BULine Q e o A B x y z := by
  let exit := ∃ y z, (C y ∨ SameRow Q x y) ∧ ¬ SameRow Q x z ∧ BULine Q e o A B x y z
  let H := fun u => BULive Q e o A B u ∧ (C u ∨ SameRow Q x u ∨ exit)
  have transfer : ∀ u v z, SameRow Q x u → (C v ∨ SameRow Q x v) →
      BULine Q e o A B u v z → SameRow Q x z ∨ exit := by
    intro u v z xu cv line
    rcases hs_row_cases w x z with xz|ne
    · exact .inl xz
    obtain ⟨a,b,i,j,ha,hb,⟨y,t,hit,au,tb⟩,lv,lz,uv,iz,aa⟩ := line
    have ux := am_rev xu
    exact .inr ⟨v,z,cv,ne,a,b,i,j,ha,hb,
      ⟨y,t,bcu_move w hit ux am_refl,am_move w au am_refl ux am_refl,tb⟩,lv,lz,
      (ag_rows w ux am_refl am_refl).mp uv,iz,aa⟩
  have rule : BUClosed Q e o A B H := by
    refine ⟨fun _ h => h.1,?_,?_⟩
    · rintro u v ⟨live,old|same|out⟩ uv
      · exact ⟨bu_live_move w live uv,.inl (closed.2.1 u v old uv)⟩
      · exact ⟨bu_live_move w live uv,.inr (.inl (am_trans same uv))⟩
      exact ⟨bu_live_move w live uv,.inr (.inr out)⟩
    intro u v z hu hv line
    refine ⟨(bu_live_closed w).2.2 u v z hu.1 hv.1 line,?_⟩
    rcases hu.2 with cu|xu|out
    · rcases hv.2 with cv|xv|out
      · exact .inl (closed.2.2 u v z cu cv line)
      · obtain ⟨a,b,i,j,ha,hb,lu,lv,lz,uv,iz,aa⟩ := line
        exact .inr (transfer v u z xv (.inl cu)
          ⟨a,b,i,j,ha,hb,lv,lu,lz,an_swap w uv,iz,aa⟩)
      exact .inr (.inr out)
    · rcases hv.2 with cv|xv|out
      · exact .inr (transfer u v z xu (.inl cv) line)
      · exact .inr (transfer u v z xu (.inr xv) line)
      exact .inr (.inr out)
    exact .inr (.inr out)
  obtain ⟨t,xt,miss,back⟩ := free.2 x bu_seed free.1
  have ht := xt H rule (fun u cu => ⟨closed.1 u cu,.inl cu⟩) ⟨pt,.inr (.inl am_refl)⟩
  exact (ht.2.resolve_left miss).resolve_left (fun eq =>
    back (fun _ family _ seed => family.2.1 t x seed (am_rev eq)))

#print axioms blo_free
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
