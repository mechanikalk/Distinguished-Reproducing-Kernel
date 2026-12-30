import ParticleGradeSelection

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

/-- The reversed product in the adjoint law can be restored
    to its original order for the recovered scalar rows. -/
theorem particle_grade_star_mul (w : rw_marked Q e o f M D₀ P)
    (ha : am_star Q e o a A) (hb : am_star Q e o b B)
    (ab : am_mul Q e o a b x) (other : am_mul Q e o A B y) :
    am_star Q e o x y :=
  am_anti w ha hb ab (aq_comm w other (am_star_axis w (am_star_rev w hb)))

/-- Two exchanged columns have conjugate ray coefficients.
    Fixed multipliers therefore give a Hermitian comparison at
    every pair of points, including off the diagonal. -/
theorem particle_grade_columns (w : rw_marked Q e o f M D₀ P) (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (weights : ∀ F' G', 𝓣 F' G' ↔ WeightedSections Q e o K I J N W F' G')
    (sI : am_star Q e o I I) (sJ : am_star Q e o J J)
    (sN : am_star Q e o N N) (sW : am_star Q e o W W) :
    ∀ x y F' G' a b, 𝓣 (fun u z => K u y z) F' → 𝓣 (fun u z => K u x z) G' →
        F' x a → G' y b → am_star Q e o a b := by
  intro x y F' G' z v out out' fz gv
  obtain ⟨a,xy,_⟩ := ap_total w x y
  obtain ⟨A,yx,_⟩ := ap_total w y x
  have sa := aq_star w xy yx
  have st := rc_self w (rc_succ (rc_succ (count_one w) two) three)
  have rt := am_star_axis w st
  obtain ⟨h,aa,_⟩ := am_total w xy.1 a
  obtain ⟨H,AA,_⟩ := am_total w yx.1 A
  have sh := particle_grade_star_mul w sa sa aa AA
  obtain ⟨_,ah,_⟩ := am_total w xy.1 h
  obtain ⟨_,AH,_⟩ := am_total w yx.1 H
  obtain ⟨_,ta,_⟩ := am_total w rt a
  obtain ⟨_,tA,_⟩ := am_total w rt A
  obtain ⟨_,th,_⟩ := am_total w rt h
  obtain ⟨_,tH,_⟩ := am_total w rt H
  have sb := particle_grade_star_mul w st sa ta tA
  have sc := particle_grade_star_mul w st sh th tH
  have sd := particle_grade_star_mul w sa sh ah AH
  obtain ⟨_,_,_,_,_,_,ie,jb,nc,wd,ac,bd,sum⟩ := particle_weighted_read w kc two three
    ((weights _ _).mp out) (particle_column_law w kc two three xy aa ah ta th) fz
  obtain ⟨_,_,_,_,_,_,ie',jb',nc',wd',ac',bd',sum'⟩ := particle_weighted_read w kc two three
    ((weights _ _).mp out') (particle_column_law w kc two three yx AA AH tA tH) gv
  exact ap_star_add w
    (ap_star_add w (particle_grade_star_mul w sI am_star_one ie ie')
      (particle_grade_star_mul w sN sc nc nc') ac ac')
    (ap_star_add w (particle_grade_star_mul w sJ sb jb jb')
      (particle_grade_star_mul w sW sd wd wd') bd bd') sum sum'

/-- At the selected label the half and its negative are fixed
    under the recovered adjoint. No reality condition is supplied. -/
theorem particle_grade_adjoint (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t) (four : IntrinsicSum Q t e k)
    (third : am_mul Q e o t h e) (twice : IntrinsicSum Q h h p) (neg : IntrinsicSum Q e g o)
    (rt : am_mul Q e o r t U)
    (normal : OperatorMode Q e o K L U t k t 𝓣) : ∀ x y F' G' a b, 𝓣 (fun u z => K u y z) F' → 𝓣 (fun u z => K u x z) G' →
        F' x a → G' y b → am_star Q e o a b := by
  obtain ⟨op,I,J,N,W,unit,mode,test⟩ := normal
  have weights := (particle_operator_lift w kc lp two three four unit mode).2 _ op test
  obtain ⟨half,no,jw⟩ := particle_half_mode w kc lp two three four third twice neg rt unit mode am_refl
  obtain ⟨v,_,jv,_⟩ := am_star_total w mode.2.1
  obtain ⟨_,vv⟩ := (an_group w).reversible.toProbeSum.total v v
  have same := am_star_congr w (ap_star_add w jv jv half vv) am_star_one am_refl
  have vj := (am_cancel w (ri_two_live w two) ((ri_double w two).mpr vv)
    ((ri_double w two).mpr half)).mpr same
  have sj := am_star_move w jv am_refl vj
  exact particle_grade_columns w kc two three weights
    (am_star_move w am_star_one (am_rev unit) (am_rev unit)) sj
    (am_star_move w am_star_zero (am_rev no) (am_rev no)) (ro_difference w sj am_star_zero jw)

#print axioms particle_grade_star_mul
#print axioms particle_grade_columns
#print axioms particle_grade_adjoint
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
