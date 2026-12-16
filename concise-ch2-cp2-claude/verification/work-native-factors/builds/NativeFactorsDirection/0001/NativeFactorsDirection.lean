import NativeFactorsLift
import NativeFactorsResidual

/-! Incidence comparisons on the contact row characterize the direction response. Every central map returning u to x gives the same test on an active row. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

variable (p : Spine Q e f o) (anc : Anchor Q e) (r₀ : RowChart Q e f o x y u)
include p anc r₀

theorem return_tests (nx : ¬ Origin Q x) (n : Generation.Parallel Q N) (no : N o o)
    (nu : N u x) (nw : N w b) (h : Relay Q e x y w z)
    (q₀ : Q x t) (s₀ : PointShift Q o y v t) : EqualTests Q o z t b v := by
  obtain ⟨_,ra,g,_⟩ := form_value p true x y
  have nz : ¬ Origin Q u := by
    intro bad
    apply nx
    intro a k
    obtain ⟨_,_,i⟩ := r₀ a
    exact bad _ (i.mp k)
  obtain ⟨_,ne⟩ := n.total e
  have eq := fixed_scale p nz (move_scale p n no ne nu) (row_scaled p anc g r₀).2
  obtain rfl := eq
  obtain ⟨_,rb,l,_⟩ := pair_value p w v
  obtain ⟨_,m⟩ := p.product ra rb
  have j := relay_residual p anc h g q₀ ((point_shift p _ _ _).mp s₀) l m
  exact (equal_tests p j (pair_left p n no ne nw l m)).mpr rfl

theorem contact_lift (w z : X) : ContactLift Q o x y u w z ↔ Relay Q e x y w z := by
  constructor
  · rintro ⟨zero,_,c,n,no,nu,nw,k⟩
    obtain ⟨d,h⟩ := relay_total p x y w
    apply relay_rows h
    rcases point_origin_split p x with hx|nx
    · obtain rfl := p.pin hx
      exact fun a => (relay_origin p h a).symm.trans (zero p.origin a)
    apply detect_active p nx
    intro t qt a v
    obtain ⟨b,s⟩ := (sum_laws p).reversible.onto y t
    have sh := (point_shift p _ _ _).mpr s
    obtain ⟨_,_,j,_⟩ := pair_value p z t
    obtain ⟨_,_,l,_⟩ := pair_value p c b
    have first := return_tests p anc r₀ nx n no nu nw h qt sh
    have eq := ((equal_tests p v l).mp first).trans ((equal_tests p j l).mp (k _ _ qt sh)).symm
    exact eq.symm ▸ j
  intro h
  obtain ⟨_,_,g,_⟩ := form_value p true x y
  obtain ⟨na,m⟩ := row_scaled p anc g r₀
  obtain ⟨_,n,no,_,nu⟩ := ((point_scale p _ _ _).mpr m).resolve_left
    (fun a => na (a.1.symm ▸ p.origin))
  obtain ⟨_,nw⟩ := n.total w
  refine ⟨?_,_,_,n,no,nu,nw,?_⟩
  · intro hx
    obtain rfl := p.pin hx
    exact relay_origin p h
  intro t v qt sh
  exact return_tests p anc r₀ (fun a => a _ qt) n no nu nw h qt sh

#print axioms return_tests
#print axioms contact_lift
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
