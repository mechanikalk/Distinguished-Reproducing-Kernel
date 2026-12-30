import ParticleClosureRecover
import ParticleClosureSymmetry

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

/-- Return a product to the quadratic section space. Every possible
    representative has the same graph, and its measured mean reads
    the product multiplier. The opposite order follows by symmetry. -/
theorem particle_closure_table (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (neg : IntrinsicSum Q e g o) (ck : TableAction K R') (dk : TableAction K S')
    (back : ∀ u v z, R' u v → S' u z → IntrinsicSum Q v z u)
    (xy : R' x y) (xz : S' x z)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pj : PowerSpace Q e o K r J')
    (rh : Aligned Q e h) (unit : CyclicMean Q e o t x y z J' e)
    (square : ∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s)
    (product : ∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p) :
    (∀ a u s, AreaOutput Q e o f H' a u → AreaOutput Q e o f H' u s → am_mul Q e o t a s) ∧
    (∀ x y p u, AreaOutput Q e o f I' x y → AreaOutput Q e o f H' y p →
      AreaOutput Q e o f J' x u → am_mul Q e o h u p) ∧
    (∀ a u v p q, AreaOutput Q e o f H' a u → AreaOutput Q e o f I' a v →
      AreaOutput Q e o f I' u p → AreaOutput Q e o f H' v q → IntrinsicSum Q p q o) ∧
    PowerSpace Q e o K r (SectionScale Q e o h J') ∧
    ∀ D', PowerSpace Q e o K r D' →
      ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) ↔
        Equivalent D' (SectionScale Q e o h J')) ∧
      ((∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
        AreaOutput Q e o f D' x p) →
        ∀ c, CyclicMean Q e o t x y z D' c ↔ SameRow Q c h) := by
  have ps := (particle_power_space w kc lp r).2.1.1 h J' rh pj
  have realize : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f (SectionScale Q e o h J') x p := by
    intro a u p au up
    obtain ⟨v,av,_⟩ := particle_area_total w kc two three pj a
    exact particle_closure_scale w av (product a u p v au up av)
  refine ⟨square,product,particle_closure_symmetry w kc two three ph pi ps realize,ps,?_⟩
  intro D' pd
  have unique := fun test => particle_closure_unique w kc two three ph pi pd ps test realize
  refine ⟨⟨unique,?_⟩,?_⟩
  · intro eq a u p au up b
    obtain ⟨c,i,j,k,d,l,ac,ai,bj,ck',pb,id,lj⟩ := realize a u p au up b
    exact ⟨c,i,j,k,d,l,ac,(eq a i).mpr ai,(eq b j).mpr bj,(eq c k).mpr ck',pb,id,lj⟩
  intro test c
  have eq := unique test
  have cycle := particle_cyclic_mean w kc lp two three neg ck dk back xy xz
  obtain ⟨i,j,k,m,n,xi,yj,zk,jk,im,th⟩ := cycle.2.2.2.1 J' e h h unit (am_one_right w rh)
  have hit : CyclicMean Q e o t x y z D' h :=
    ⟨i,j,k,m,n,(eq x i).mpr xi,(eq y j).mpr yj,(eq z k).mpr zk,jk,im,th⟩
  obtain ⟨v,_,read⟩ := cycle.1 D' pd
  have hv := (read h).mp hit
  exact ⟨fun value => am_trans ((read c).mp value) (am_rev hv),
    fun ch => (read c).mpr (am_trans ch hv)⟩

#print axioms particle_closure_table
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
