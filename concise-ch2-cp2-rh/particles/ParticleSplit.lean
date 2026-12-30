import ParticleSpan
import ParticleInterpolate
import ParticlePull
import ParticleBisect

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C D E F G H I J N R S T U V W Y Z : X}

variable {L₁ L₂ X₁ X₂ A₁ A₂ B₁ B₂ C₁ C₂ G₁ G₂ U₁ U₂ Z₁ Z₂ : X}

variable {F' G' H' I' J' : X → X → Prop}

/-- A pair of opposite samples separates the even and odd responses
    at the square of the common scale. Both are actual sections. -/
theorem particle_split_pair (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F')
    (sp : IntrinsicSum Q s p o) (ns : ¬ SameRow Q s o) (ss : am_mul Q e o s s n) :
    ∃ G' H', SectionSpan Q e o (fun _ => True) K G' ∧ SectionSpan Q e o (fun _ => True) K H' ∧
      ∀ x a b c d, RayLaw Q e o F' x a b c d →
        ∃ g h k l, G' x g ∧ H' x h ∧ am_mul Q e o n c k ∧ am_mul Q e o n d l ∧
          IntrinsicSum Q a k g ∧ IntrinsicSum Q b l h := by
  have rs := ad_axis w ss
  have rp := az_diff_axis w rs (am_null w) sp
  obtain ⟨U',left,move⟩ := particle_pull w kc sec rs
  obtain ⟨V',right,back⟩ := particle_pull w kc sec rp
  obtain ⟨G',H',gg,hh,split⟩ := particle_bisect w sp rs ns left right
  refine ⟨G',H',gg,hh,?_⟩
  intro x a b c d law
  obtain ⟨u,sx,_⟩ := am_total w rs x
  obtain ⟨v,px,_⟩ := am_total w rp x
  obtain ⟨y,fy⟩ := (particle_span w kc two three sec u).1
  obtain ⟨z,fz⟩ := (particle_span w kc two three sec v).1
  obtain ⟨k,l,g,h,_,_,nc,nd,ak,bl,sh,ph,gy,gz⟩ :=
    particle_ray_factor w sp ss (law s u y sx fy) (law p v z px fz)
  obtain ⟨gx,hx⟩ := split x g h _ _ y z ((move x u y sx).mpr fy)
    ((back x v z px).mpr fz) sh ph gy gz
  exact ⟨g,h,k,l,gx,hx,nc,nd,ak,bl⟩

/-- Extract all four components within the span. The same four
    sections work at every input, including singular columns.
    Either scalar quarter turn may be used. -/
theorem particle_split (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (sec : SectionSpan Q e o (fun _ => True) K F') (hi : Turn Q e o i) :
    ∃ A' B' C' D' : X → X → Prop,
      SectionSpan Q e o (fun _ => True) K A' ∧ SectionSpan Q e o (fun _ => True) K B' ∧
      SectionSpan Q e o (fun _ => True) K C' ∧ SectionSpan Q e o (fun _ => True) K D' ∧
      ∀ x a b c d, RayLaw Q e o F' x a b c d → A' x a ∧ B' x b ∧ C' x c ∧ D' x d := by
  obtain ⟨n,en,ii⟩ := hi
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  have ni : ¬ SameRow Q i o := fun io =>
    am_one_live w ((am_zero w (an_square_inverse w en ii ip)).mpr (.inl io))
  obtain ⟨G',H',gg,hh,plus⟩ :=
    particle_split_pair w kc two three sec en (am_one_live w) am_one_left
  obtain ⟨I',J',ii',jj,minus⟩ := particle_split_pair w kc two three sec ip ni ii
  obtain ⟨A',C',aa,cc,even⟩ := particle_bisect w en am_unit (am_one_live w) gg ii'
  obtain ⟨B',D',bb,dd,odd⟩ := particle_bisect w en am_unit (am_one_live w) hh jj
  refine ⟨A',B',C',D',aa,bb,cc,dd,?_⟩
  intro x a b c d law
  obtain ⟨g,h,_,_,gx,hx,ec,ed,ac,bd⟩ := plus _ _ _ _ _ law
  obtain ⟨u,v,_,_,ix,jx,nc,nd,ac',bd'⟩ := minus _ _ _ _ _ law
  obtain ⟨ax,cx⟩ := even x a c _ _ g u gx ix ec nc ac ac'
  obtain ⟨bx,dx⟩ := odd x b d _ _ h v hx jx ed nd bd bd'
  exact ⟨ax,bx,cx,dx⟩

#print axioms particle_split_pair
#print axioms particle_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
