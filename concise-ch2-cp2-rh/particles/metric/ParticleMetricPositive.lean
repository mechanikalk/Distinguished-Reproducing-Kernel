import ParticleMetricPair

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

/-- A positively weighted scalar norm is a real square. Its vanishing
    forces the original reading to vanish. -/
theorem particle_metric_weighted (w : rw_marked Q e o f M D₀ P)
    (pp : ro_positive Q e o p) (sa : am_star Q e o a A)
    (pa : am_mul Q e o p a d) (da : am_mul Q e o d A u) :
    ro_real_square Q e o u ∧ (SameRow Q u o → SameRow Q a o) := by
  obtain ⟨i,aa,_⟩ := am_total w (am_star_axis w sa) A
  have diag := hs_pair_product w (am_star_rev w sa) aa
  have pi := particle_reassociate w pa aa da
  exact ⟨ro_product w pp.1 (ro_diag w diag) pi,fun uo =>
    (ah_anisotropic w diag).mp (((am_zero w pi).mp uo).resolve_left pp.2)⟩

/-- Split a single paired reading into its own weighted norm and
    its contribution from the common sum. -/
theorem particle_metric_split (w : rw_marked Q e o f M D₀ P)
    (pp : ro_positive Q e o p) (sa : am_star Q e o a A)
    (pa : am_mul Q e o p a d) (dn : IntrinsicSum Q d n x) (xa : am_mul Q e o x A u) :
    ∃ i j, IntrinsicSum Q i j u ∧ am_mul Q e o n A j ∧
      ro_real_square Q e o i ∧ (SameRow Q i o → SameRow Q a o) := by
  have rd := am_closed w pa (am_star_axis w sa)
  obtain ⟨i,da,_⟩ := am_total w rd A
  obtain ⟨j,na,_⟩ := am_total w (az_diff_axis w rd (ad_axis w xa) dn) A
  exact ⟨i,j,ad_right w (an_group w) dn da na xa,na,particle_metric_weighted w pp sa pa da⟩

/-- The three common contributions combine to the weighted norm of
    the sum. The three individual norms force every input to vanish
    when the whole pairing vanishes. -/
theorem particle_metric_positive (w : rw_marked Q e o f M D₀ P)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (tt : am_mul Q e o t t p)
    (sa : am_star Q e o a A) (sb : am_star Q e o b B) (sc : am_star Q e o c C)
    (bc : IntrinsicSum Q b c i) (sum : IntrinsicSum Q a i m)
    (tm : am_mul Q e o t m n)
    (pa : am_mul Q e o p a d) (pb : am_mul Q e o p b h) (pc : am_mul Q e o p c k)
    (dn : IntrinsicSum Q d n x) (hn : IntrinsicSum Q h n y) (kn : IntrinsicSum Q k n z)
    (xa : am_mul Q e o x A u) (yb : am_mul Q e o y B v) (zc : am_mul Q e o z C l)
    (vl : IntrinsicSum Q v l q) (all : IntrinsicSum Q u q s) :
    ro_real_square Q e o s ∧
      (SameRow Q s o → SameRow Q a o ∧ SameRow Q b o ∧ SameRow Q c o) := by
  have cr := rc_succ (count_one w) two
  have pt : ro_positive Q e o t :=
    ⟨roc_nonnegative w (rc_succ cr three),roc_live w cr three⟩
  have pp : ro_positive Q e o p :=
    ⟨ro_product w pt.1 pt.1 tt,aq_live w tt pt.2 pt.2⟩
  obtain ⟨a₁,a₂,aa,na,ra,za⟩ := particle_metric_split w pp sa pa dn xa
  obtain ⟨b₁,b₂,bb,nb,rb,zb⟩ := particle_metric_split w pp sb pb hn yb
  obtain ⟨c₁,c₂,cc,nc,rc,zc'⟩ := particle_metric_split w pp sc pc kn zc
  have add := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,bc'⟩ := add B C
  obtain ⟨N,sum'⟩ := add A I
  have sm := ap_star_add w sa (ap_star_add w sb sc bc bc') sum sum'
  obtain ⟨i₁,first⟩ := add b₁ c₁
  obtain ⟨i₂,second⟩ := add b₂ c₂
  obtain ⟨m₁,own⟩ := add a₁ i₁
  obtain ⟨m₂,common⟩ := add a₂ i₂
  have whole := raq_medial w aa (raq_medial w bb cc first second vl) own common all
  have nm := particle_merge w sum' na (particle_merge w bc' nb nc second) common
  have shared := (particle_metric_weighted w pt sm tm nm).1
  have pair := ro_add w rb rc first
  have separate := ro_add w ra pair own
  refine ⟨ro_add w separate shared whole,?_⟩
  intro so
  have mo := (ro_proper w separate shared ((ag_rows w am_refl am_refl so).mp whole)).1
  obtain ⟨ao,io⟩ := ro_proper w ra pair ((ag_rows w am_refl am_refl mo).mp own)
  obtain ⟨bo,co⟩ := ro_proper w rb rc ((ag_rows w am_refl am_refl io).mp first)
  exact ⟨za ao,zb bo,zc' co⟩

#print axioms particle_metric_weighted
#print axioms particle_metric_split
#print axioms particle_metric_positive
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
