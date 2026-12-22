import ParticleAreaReturn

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

/-- At the repeated input, the area recovers twice the value of
    the quadratic. This also applies when the output is zero. -/
theorem particle_closure_diagonal (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (xu : AreaOutput Q e o f H' x u)
    (xa : H' x a) : ∃ b, am_mul Q e o r a b ∧ wa Q e f o u x b := by
  have law := an_group w
  have rr := an_sum_axis w am_unit am_unit two
  obtain ⟨z,i,j,c,d,p,xx,xi,xj,zc,ux,id,pj⟩ := xu x
  have eq := particle_section_single w kc two three ph.1 xi xa
  have eq' := particle_section_single w kc two three ph.1 xj xa
  obtain ⟨n,rr',_⟩ := am_total w rr r
  have pow := (rpow_step w (rpow_one w rr) two).mpr rr'
  obtain ⟨_,na,zn⟩ := particle_power_gain w ph.2 pow x z a ((ri_double w two).mpr xx) xa
  obtain ⟨b,ra,_⟩ := am_total w rr a
  have nc := particle_section_single w kc two three ph.1 zn zc
  have rbc := particle_reassociate w rr' ra (am_move w na am_refl am_refl nc)
  have aa := (ri_double w two).mp ra
  have bb := (ri_double w two).mp rbc
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  have ad := (ag_rows w eq am_refl am_refl).mp id
  have pa := (ag_rows w am_refl eq' am_refl).mp pj
  have bd := raq_medial w ad (zero a).2 aa (zero d).2 pa
  exact ⟨b,ra,wa_compat w ux am_refl am_refl (law.cancel bd bb am_refl)⟩

/-- The product reading, if represented by a quadratic, determines
    its entire graph. -/
theorem particle_closure_unique (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (pi : PowerSpace Q e o K r I')
    (pd : PowerSpace Q e o K r D') (pj : PowerSpace Q e o K r J')
    (left : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f D' x p)
    (right : ∀ x u p, AreaOutput Q e o f I' x u → AreaOutput Q e o f H' u p →
      AreaOutput Q e o f J' x p) :
    Equivalent D' J' := by
  apply particle_tripod_equal w kc two three pd pj
  intro x
  obtain ⟨u,xu,_⟩ := particle_area_total w kc two three pi x
  obtain ⟨p,up,_⟩ := particle_area_total w kc two three ph u
  obtain ⟨a,da⟩ := (particle_span w kc two three pd.1 x).1
  obtain ⟨b,jb⟩ := (particle_span w kc two three pj.1 x).1
  obtain ⟨_,ra,px⟩ := particle_closure_diagonal w kc two three pd (left x u p xu up) da
  obtain ⟨_,rb,px'⟩ := particle_closure_diagonal w kc two three pj (right x u p xu up) jb
  have ba := (am_cancel w (ri_two_live w two) rb ra).mpr (wa_unique w px' px)
  exact ⟨a,da,particle_section_rows w kc pj.1 jb ba⟩

/-- Scaling the section scales the output, with the same scalar
    in both places. -/
theorem particle_closure_scale (w : rw_marked Q e o f M D₀ P)
    (xu : AreaOutput Q e o f J' x u) (hu : am_mul Q e o h u p) :
    AreaOutput Q e o f (SectionScale Q e o h J') x p := by
  intro y
  obtain ⟨z,a,b,c,d,l,xy,xa,yb,zc,uy,ad,lb⟩ := xu y
  have rh := ad_axis w hu
  obtain ⟨A,ha,_⟩ := am_total w rh a
  obtain ⟨B,hb,_⟩ := am_total w rh b
  obtain ⟨C,hc,_⟩ := am_total w rh c
  obtain ⟨D,hd,_⟩ := am_total w rh d
  obtain ⟨_,hl,_⟩ := am_total w rh l
  exact ⟨z,A,B,C,D,_,xy,⟨a,xa,ha⟩,⟨b,yb,hb⟩,⟨c,zc,hc⟩,
    wa_scale w uy hu hd,ag_distrib w ad ha hd hl,ag_distrib w lb hl hb hc⟩

#print axioms particle_closure_diagonal
#print axioms particle_closure_unique
#print axioms particle_closure_scale
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
