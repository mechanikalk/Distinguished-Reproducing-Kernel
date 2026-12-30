import ParticlePrimitiveReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop} {R' F' : X → X → Prop}
variable {e o f : X}

/-- Compare the values of two sections at points related by reversal. -/
def PartnerRead (Q : X → X → Prop) (e o : X) (R' F' G' : X → X → Prop) : Prop :=
  ∀ x y a b, R' x y → F' x a → G' y b → am_star Q e o a b

/-- Reversing the arguments conjugates the pairing, hence also its
    shifted cube. The column with the reversed label therefore gives
    the partner of a column. Conjugating the scalar at each scaling
    extends the construction through the entire compact span. -/
theorem particle_partner_span (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rev : ReverseReading K L R') (sec : SectionSpan Q e o (fun _ => True) K F') :
    ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧ PartnerRead Q e o R' F' G' := by
  refine sec (fun H' => ∃ G', SectionSpan Q e o (fun _ => True) K G' ∧
    PartnerRead Q e o R' H' G') ?_ ?_ ?_ ?_
  · intro t _
    obtain ⟨u,tu⟩ := rev.1 t
    refine ⟨_,particle_column Q e o K u,?_⟩
    intro x y a b xy xa yb
    obtain ⟨p,xt,_,_,ep,pp,pa⟩ := (kc x t a).mp xa.2
    obtain ⟨_,yu,_,_,eq,qq,qb⟩ := (kc y u b).mp yb
    have uy := ((particle_reverse_pair w kc lp rev.1).mp rev xy tu p).mp xt
    have star := ap_star_add w am_star_one (aq_star w uy yu) ep eq
    exact ac_star_product w star (ac_star_product w star star pp qq) pa qb
  · rintro s H' rs ⟨G',sg,read⟩
    obtain ⟨t,rt,st,_⟩ := am_star_total w rs
    refine ⟨SectionScale Q e o t G',fun S col mul add eq =>
      mul t G' rt (sg S col mul add eq),?_⟩
    rintro x y a b xy ⟨i,hi,si⟩ ⟨j,gj,tj⟩
    exact ac_star_product w st (read x y i j xy hi gj) si tj
  · rintro H' J' ⟨G',sg,first⟩ ⟨U',su,second⟩
    refine ⟨SectionAdd Q G' U',fun S col mul add eq =>
      add G' U' (sg S col mul add eq) (su S col mul add eq),?_⟩
    rintro x y a b xy ⟨i,j,hi,hj,ij⟩ ⟨p,q,gp,uq,pq⟩
    exact ap_star_add w (first x y i p xy hi gp) (second x y j q xy hj uq) ij pq
  rintro H' J' ⟨G',sg,read⟩ same
  exact ⟨G',sg,fun x y a b xy ja gb => read x y a b xy ((same x a).mpr ja) gb⟩

#print axioms PartnerRead
#print axioms particle_partner_span

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
