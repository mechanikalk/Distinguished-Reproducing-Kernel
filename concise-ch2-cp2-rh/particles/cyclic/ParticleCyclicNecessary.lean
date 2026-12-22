import ParticleCyclicRotate
import ParticleCyclicMean

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ Ψ : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- Add the three translates before comparing invariant scalar values.
    Only single valuedness, scaling, addition, and invariance under
    the one measured motion are used. Normalization is at the mixed product. -/
theorem particle_cyclic_necessary (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S') (cl : TableAction L R')
    (back : ∀ x y z, R' x y → S' x z → IntrinsicSum Q y z x)
    (xy : R' x y) (xz : S' x z)
    (unique : ∀ H' J' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r J' →
      H' x a → H' y b → H' z c → J' x a → J' y b → J' z c → Equivalent H' J')
    (pb : PowerSpace Q e o K r B') (bx : B' x e) (by' : B' y e) (bz : B' z e) :
    ∀ F : (X → X → Prop) → X → Prop,
      F B' e →
      (∀ H' a b, PowerSpace Q e o K r H' → F H' a → F H' b → SameRow Q a b) →
      (∀ H' s a b, PowerSpace Q e o K r H' → am_mul Q e o s a b →
        F H' a → F (SectionScale Q e o s H') b) →
      (∀ H' I' a b c, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        F H' a → F I' b → IntrinsicSum Q a b c → F (SectionAdd Q H' I') c) →
      (∀ H' I' a, PowerSpace Q e o K r H' → PowerSpace Q e o K r I' →
        SectionMove R' H' I' → F H' a → F I' a) →
      ∀ H' a, PowerSpace Q e o K r H' → F H' a → CyclicMean Q e o t x y z H' a := by
  intro F unit single scale add move H' a ph ha
  obtain ⟨i,hi⟩ := (particle_span w kc two three ph.1 x).1
  obtain ⟨j,hj⟩ := (particle_span w kc two three ph.1 y).1
  obtain ⟨k,hk⟩ := (particle_span w kc two three ph.1 z).1
  have space := particle_power_space w kc lp r
  obtain ⟨I',pi,pull⟩ := particle_space_pull space ck cl ph
  obtain ⟨J',pj,next⟩ := particle_space_pull space ck cl pi
  obtain ⟨ix,iy,iz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz ph pull
  obtain ⟨jx,jy,jz⟩ := particle_cyclic_rotation w kc lp two three neg ck dk back xy xz pi next
  have ij := (ix j).mpr hj
  have ik := (iy k).mpr hk
  have ii := (iz i).mpr hi
  have jk := (jx k).mpr ik
  have ji := (jy i).mpr ii
  have jj := (jz j).mpr ij
  have hj' : SectionMove R' H' J' := particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique ph pj hi hj hk ji jj jk
  have fj := move H' J' a ph pj hj' ha
  have fi := move J' I' a pj pi (fun {_ _} uv c => next _ _ c uv) fj
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,ku⟩ := plus j k
  obtain ⟨v,iv⟩ := plus i u
  obtain ⟨p,ki⟩ := plus k i
  have jp := az_rotate w ku ki (an_swap w iv)
  obtain ⟨q,iq⟩ := plus i j
  have kq := az_rotate w ki iq (an_swap w jp)
  have aligned := fun {h b} (hit : H' h b) => particle_section_aligned w kc ph.1 hit
  have rv := an_sum_axis w (aligned hi) (an_sum_axis w (aligned hj) (aligned hk) ku) iv
  have mul := space.2.1.1 v _ rv pb
  have sum := space.2.1.2 _ _ pi pj
  have all := space.2.1.2 _ _ ph sum
  have act : SectionMove R' (SectionAdd Q H' (SectionAdd Q I' J')) (SectionScale Q e o v B') :=
    particle_cyclic_move w kc lp two three neg ck dk cl back xy xz unique all mul
      (a:=v) (b:=v) (c:=v)
    ⟨i,u,hi,⟨j,k,ij,jk,ku⟩,iv⟩ ⟨j,p,hj,⟨k,i,ik,ji,ki⟩,jp⟩ ⟨k,q,hk,⟨i,j,ii,jj,iq⟩,kq⟩
    ⟨e,by',am_one_right w rv⟩ ⟨e,bz,am_one_right w rv⟩ ⟨e,bx,am_one_right w rv⟩
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨b,ra,_⟩ := am_total w rr a
  obtain ⟨c,ta,_⟩ := am_total w (an_sum_axis w rr am_unit three) a
  have aa := ad_right w (an_group w) two am_one_left am_one_left ra
  have ab := ad_right w (an_group w) (an_swap w three) am_one_left ra ta
  have value := add _ _ _ _ _ ph sum ha (add _ _ _ _ _ pi pj fi fj aa) ab
  have cv := single _ c v mul (move _ _ c all mul act value) (scale _ _ _ _ pb (am_one_right w rv) unit)
  exact ⟨i,j,k,u,v,hi,hj,hk,ku,iv,am_move w ta am_refl am_refl cv⟩

#print axioms particle_cyclic_necessary
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
