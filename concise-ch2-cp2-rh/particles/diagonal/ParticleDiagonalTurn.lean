import ParticleDiagonalOdd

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

/-- The quarter-turn preserves the norm and negates the square.
    A second comparison of opposite values therefore separates
    the two odd coefficients. -/
theorem particle_diagonal_turn (w : rw_marked Q e o f M D₀ P)
    (su : NormAt Q e o s u) (ss : am_mul Q e o s s p) :
    ∃ t q, NormAt Q e o t u ∧ am_mul Q e o t t q ∧ IntrinsicSum Q p q o := by
  obtain ⟨i,hi⟩ := turn_exists w
  have ri := turn_axis w hi
  obtain ⟨b,_,ib,_⟩ := am_star_total w ri
  have ie : NormAt Q e o i e := ⟨b,ib,(turn_star w hi ib).2⟩
  obtain ⟨t,is',_⟩ := am_total w ri s
  obtain ⟨g,eg,ii⟩ := hi
  obtain ⟨q,pq,_⟩ := (an_group w).inverse p
  exact ⟨t,q,particle_diagonal_phase w ie su is',aq_quad w ii ss is' is' ((an_left w eg).mpr pq),pq⟩

/-- The four measurements at s, -s, is, -is give
    u C + (B + u² D) = n for the three joint norms B, C, D.
    No single-order property of either reading is required. -/
theorem particle_diagonal_average (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (sf : SectionSpan Q e o (fun _ => True) K F')
    (sg : SectionSpan Q e o (fun _ => True) K G')
    (diag : DiagonalPair Q e o F' G')
    (law : RayLaw Q e o F' x o b c d) (other : RayLaw Q e o G' x o B C D)
    (xx : ap_value Q e o x x n)
    (jb : JointNorm Q e o b B i) (jc : JointNorm Q e o c C j)
    (jd : JointNorm Q e o d D k) (su : NormAt Q e o s u) (nu : ¬ SameRow Q u o)
    (uj : am_mul Q e o u j a) (uu : am_mul Q e o u u q) (qk : am_mul Q e o q k z) :
    ∃ h, IntrinsicSum Q i z h ∧ IntrinsicSum Q a h n := by
  have rs : Aligned Q e s := by
    obtain ⟨_,st,_⟩ := su
    exact am_star_axis w st
  obtain ⟨p,ss,_⟩ := am_total w rs s
  obtain ⟨l,v,lu,ll,pv⟩ := particle_diagonal_turn w su ss
  obtain ⟨_,_,_,_,m,pd,pD,by',BY,ym,am⟩ :=
    particle_diagonal_odd w kc two three sf sg diag law other xx jb jc jd su nu ss uj
  obtain ⟨_,_,_,_,_,vd,vD,bz,BZ,zn,an⟩ :=
    particle_diagonal_odd w kc two three sf sg diag law other xx jb jc jd lu nu ll uj
  have nm := (an_group w).cancel an am am_refl
  have both := particle_diagonal_scale w (particle_diagonal_square w su ss uu) jd pd pD qk
  have dv := ad_right w (an_group w) pv pd vd am_zero_left
  have DV := ad_right w (an_group w) pv pD vD am_zero_left
  exact ⟨m,particle_diagonal_balance w dv DV by' bz BY BZ jb both ym
    (particle_diagonal_rows w zn nm),am⟩

#print axioms particle_diagonal_turn
#print axioms particle_diagonal_average
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
