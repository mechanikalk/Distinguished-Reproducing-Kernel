import ParticleAreaRead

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

/-- Form the two readings before imposing any comparison of maps. -/
theorem particle_area_build (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rj : Aligned Q e j)
    (rk : Aligned Q e k) (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i j k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (ja : am_mul Q e o j a A) (jb : am_mul Q e o j b B) :
    ∃ p c d C D h, AreaOutput Q e o f H' x p ∧
      ap_value Q e o p e c ∧ ap_value Q e o p f d ∧
      am_mul Q e o I a C ∧ am_mul Q e o N b D ∧
      IntrinsicSum Q A D c ∧ IntrinsicSum Q B C h ∧ IntrinsicSum Q d h o := by
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨C,ia,_⟩ := am_total w (an_sum_axis w ri ri ii) a
  obtain ⟨D,kb,_⟩ := am_total w (an_sum_axis w rk rk kk) b
  obtain ⟨c,ac⟩ := sum A D
  obtain ⟨h,bh⟩ := sum B C
  obtain ⟨d,_,dh⟩ := (an_group w).inverse h
  have rc := an_sum_axis w (am_closed w ja xa.1) (am_closed w kb xb.1) ac
  have rh := an_sum_axis w (am_closed w jb xb.1) (am_closed w ia xa.1) bh
  obtain ⟨p,_,_,_,df,cd⟩ := particle_frame_make w rc (az_diff_axis w rh (am_null w) (an_swap w dh))
  obtain ⟨pc,pd⟩ := ap_coordinates w cd df rc
  have hit := particle_area_read w kc ph ri rj rk fit ii kk xa xb pc pd ja jb ia kb ac bh dh
  exact ⟨p,c,d,C,D,h,hit,pc,pd,ia,kb,ac,bh,dh⟩

/-- Every quadratic yields an output at every point, including for
    a zero or singular quadratic. Uniqueness is equality of rows. -/
theorem particle_area_total (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (x : X) :
    ∃ p, AreaOutput Q e o f H' x p ∧ ∀ q, AreaOutput Q e o f H' x q → SameRow Q q p := by
  obtain ⟨i,j,k,ri,rj,rk,fit⟩ := (particle_block_complete w kc two three ph.1).2.2.1 ph.2
  obtain ⟨a,b,_,_,_,xa,xb,_⟩ := particle_tripod_point w x
  have sum := (an_group w).reversible.toProbeSum.total
  obtain ⟨I,ii⟩ := sum i i
  obtain ⟨N,kk⟩ := sum k k
  obtain ⟨A,ja,_⟩ := am_total w rj a
  obtain ⟨B,jb,_⟩ := am_total w rj b
  obtain ⟨p,_,_,_,_,_,hit,_⟩ := particle_area_build w kc ph ri rj rk fit ii kk xa xb ja jb
  exact ⟨p,hit,fun _ test => particle_area_unique w kc two three ph test hit⟩

/-- In the unit mean case the two output readings determine two
    simple sums, including the sign in the second one. -/
theorem particle_area_coords (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (ph : PowerSpace Q e o K r H') (ri : Aligned Q e i) (rk : Aligned Q e k)
    (fit : PlaneFit Q e o H' (BlockTwo Q e o f) i e k o)
    (ii : IntrinsicSum Q i i I) (kk : IntrinsicSum Q k k N)
    (xa : ap_value Q e o x e a) (xb : ap_value Q e o x f b)
    (xp : AreaOutput Q e o f H' x p) :
    ∃ c d C D h, ap_value Q e o p e c ∧ ap_value Q e o p f d ∧
      am_mul Q e o I a C ∧ am_mul Q e o N b D ∧
      IntrinsicSum Q a D c ∧ IntrinsicSum Q b C h ∧ IntrinsicSum Q d h o := by
  obtain ⟨q,c,d,C,D,h,hit,qc,qd,ia,kb,ac,bh,dh⟩ :=
    particle_area_build w kc ph ri am_unit rk fit ii kk xa xb am_one_left am_one_left
  have eq := particle_area_unique w kc two three ph hit xp
  exact ⟨c,d,C,D,h,ap_compat w qc eq am_refl am_refl,
    ap_compat w qd eq am_refl am_refl,ia,kb,ac,bh,dh⟩

#print axioms particle_area_build
#print axioms particle_area_total
#print axioms particle_area_coords
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
