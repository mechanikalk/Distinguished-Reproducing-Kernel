import RHSilenceExchange
import RHDiagProducts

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

/-- Composing the two partners gives one contact-preserving
    transformation in both slots. -/
theorem silence_product (sym : ∀ x y, Q x y → Q y x)
    (comm : hs_pair_order Q) (pair : sc_pair Q H G) :
    sc_pair Q (fun x y => ∃ t, H x t ∧ G t y) (fun x y => ∃ t, H x t ∧ G t y) := by
  have back := sc_swap sym pair
  have prod := sc_join pair back
  refine ⟨prod.1,prod.1,?_⟩
  intro x y i j xi yj
  obtain ⟨a,ya,aj⟩ := yj
  obtain ⟨b,yb⟩ := pair.2.1.1 y
  obtain ⟨c,bc⟩ := pair.1.1 b
  have row := comm pair back ya aj yb bc
  exact (prod.2.2 xi ⟨b,yb,bc⟩).trans (rw_column sym row).symm

/-- On every live direction there are two contacting representatives
    linked by one comparison acting identically on both slots. -/
theorem silence_pair (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q)
    (comm : hs_pair_order Q)
    (fs : Q f s) :
    ∃ H u v, sc_pair Q H H ∧ Contact.A Q f u ∧ Contact.A Q f v ∧ H u v ∧ Q u v := by
  obtain ⟨a,fa,dir,_⟩ := normalize_target sym norm fs
  obtain ⟨H,G,u,pair,fu,ua⟩ := ((echo_orbit sym norm fs a).mp
    ((dir f).mp (.inl am_refl))).resolve_left (fun z => z f (sym _ _ fa))
  obtain ⟨v,av⟩ := pair.2.1.1 a
  exact ⟨_,u,v,silence_product sym comm pair,frame_direction.mpr (pair.1.aligned fu),
    frame_direction.mpr ((pair.2.1.2.2 av f).mp (frame_direction.mp ((dir f).mp (.inl am_refl)))),
    ⟨a,ua,av⟩,(pair.2.2 fu av).mp fa⟩

/-- The square fixes every row, because it fixes a positive cell. -/
theorem silence_square (sym : ∀ x y, Q x y → Q y x)
    (norm : Normalizes Q) (pair : sc_pair Q H H)
    (uv : H u v) (hit : Q u v) (xi : H x i) (ij : H i j) : Contact.Row Q x j := by
  obtain ⟨w,vw⟩ := pair.1.1 v
  have wv := sym _ _ ((pair.2.2 uv vw).mp hit)
  exact echo_pin sym norm (repeat_paired.mpr (sc_join pair pair)) ⟨v,uv,vw⟩ ⟨i,xi,ij⟩ hit wv

#print axioms silence_product
#print axioms silence_pair
#print axioms silence_square
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
