import ParticleOperatorFixed
import ParticleFixedChart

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

variable {A' B' C' D' U' V' W' : X → X → Prop}


variable {𝒮 𝒯 : (X → X → Prop) → Prop}
variable {𝓣 𝓤 : (X → X → Prop) → (X → X → Prop) → Prop}
variable {R' S' T' Z' : X → X → Prop}

/-- The entire image of the unit column is a weighted sum of
    its own four components. No assumption of scalar action on
    a minimal family occurs in this argument. -/
theorem particle_operator_unit (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k) (op : SharedOperator Q e o K L 𝓣)
    (out : 𝓣 (fun u z => K u e z) F') :
    ∃ I J N W, Aligned Q e I ∧ Aligned Q e J ∧ Aligned Q e N ∧ Aligned Q e W ∧
      WeightedSections Q e o K I J N W (fun u z => K u e z) F' := by
  obtain ⟨A',B',C',D',aa,bb,cc,dd,pa,pb,pc,pd,_,_,_,_,take⟩ := particle_reference w kc two three
  have rt := an_sum_axis w (an_sum_axis w am_unit am_unit two) am_unit three
  have flat : ∀ s y, FramePoint Q e o f y e s → A' y e ∧ B' y t ∧ C' y t ∧ D' y e := by
    rintro s y ⟨_,_,_,sf,ey⟩
    exact take y e t t e (particle_column_law w kc two three (ap_coordinates w ey sf am_unit).1
      am_one_left am_one_left (am_one_right w rt) (am_one_right w rt))
  obtain ⟨col,sec⟩ := op.2.1 _ _ out
  obtain ⟨G',H',I',J',gg,hh,ii,jj,pg,ph,pi,pj,parts,join,_⟩ := (particle_direct_sum w kc two three).1 F' sec
  have fixed : ∀ R', TableAction K R' → TableAction L R' → R' e e →
      SectionMove R' G' G' ∧ SectionMove R' H' H' ∧ SectionMove R' I' I' ∧ SectionMove R' J' J' :=
    fun _ kr lr ee => particle_fixed_parts w kc lp two three sec gg hh ii jj parts kr
      (particle_operator_fixed op out kr lr ee)
  have ne := am_one_live w
  have nt := roc_live w (rc_succ (count_one w) two) three
  obtain ⟨I,ri,ga⟩ := particle_fixed_chart (G':=G') (F':=A') w kc lp two three four
    ((particle_spectrum w kc two three).mpr (.inl am_refl)) ⟨aa,pa⟩
    (fun _ _ pt => (flat _ _ pt).1) ne ⟨gg,pg⟩ (fun _ kr lr ee => (fixed _ kr lr ee).1)
  obtain ⟨J,rj,hb⟩ := particle_fixed_chart (G':=H') (F':=B') w kc lp two three four
    ((particle_spectrum w kc two three).mpr (.inr (.inl am_refl))) ⟨bb,pb⟩
    (fun _ _ pt => (flat _ _ pt).2.1) nt ⟨hh,ph⟩ (fun _ kr lr ee => (fixed _ kr lr ee).2.1)
  obtain ⟨N,rn,ic⟩ := particle_fixed_chart (G':=I') (F':=C') w kc lp two three four
    ((particle_spectrum w kc two three).mpr (.inr (.inr (.inl am_refl)))) ⟨cc,pc⟩
    (fun _ _ pt => (flat _ _ pt).2.2.1) nt ⟨ii,pi⟩ (fun _ kr lr ee => (fixed _ kr lr ee).2.2.1)
  obtain ⟨W,rw,jd⟩ := particle_fixed_chart (G':=J') (F':=D') w kc lp two three four
    ((particle_spectrum w kc two three).mpr (.inr (.inr (.inr am_refl)))) ⟨dd,pd⟩
    (fun _ _ pt => (flat _ _ pt).2.2.2) ne ⟨jj,pj⟩ (fun _ kr lr ee => (fixed _ kr lr ee).2.2.2)
  refine ⟨I,J,N,W,ri,rj,rn,rw,col,sec,?_⟩
  intro x z hit
  obtain ⟨g,h,⟨p,u,gp,iu,pu⟩,⟨q,v,hq,jv,qv⟩,gh⟩ := (join x z).mp hit
  obtain ⟨_,ax,ia⟩ := (ga _ _).mp gp
  obtain ⟨_,bx,jb⟩ := (hb _ _).mp hq
  obtain ⟨_,cx,nc⟩ := (ic _ _).mp iu
  obtain ⟨_,dx,wd⟩ := (jd _ _).mp jv
  obtain ⟨a,b,c,d,law⟩ := (particle_span w kc two three col x).2
  obtain ⟨xa,xb,xc,xd⟩ := take x a b c d law
  exact ⟨a,b,c,d,law,particle_blend_move w ⟨p,q,u,v,g,h,ia,jb,nc,wd,pu,qv,gh⟩
    ⟨particle_section_single w kc two three aa ax xa,particle_section_single w kc two three bb bx xb,
     particle_section_single w kc two three cc cx xc,particle_section_single w kc two three dd dx xd⟩⟩

#print axioms particle_operator_unit
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
