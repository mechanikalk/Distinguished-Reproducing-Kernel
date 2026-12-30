import ParticleDiagonalRead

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

/-- Every label has a unit perpendicular. For a live label normalize
    its companion so that the vanishing comparison survives scaling. -/
theorem particle_diagonal_basis_perp (w : rw_marked Q e o f M D₀ P) (v : X) :
    ∃ x, ap_value Q e o x x e ∧ ap_value Q e o x v o := by
  rcases ro_cases w v with vo|nv
  · exact ⟨e,ap_scalar w am_unit,
      ap_swap w (ap_compat w (ap_zero w e) (am_rev vo) am_refl am_refl) am_star_zero⟩
  obtain ⟨n,vv,_⟩ := ap_total w v v
  have live := fun no => nv ((ah_anisotropic w vv).mp no)
  obtain ⟨y,basis,_⟩ := frame_complete w vv live
  have ny := fun yo => live ((ah_anisotropic w basis.2.2.1).mpr yo)
  obtain ⟨x,a,xx,ay⟩ := particle_product_unit_label w ny
  exact ⟨x,xx,ap_linear w (ap_swap w basis.2.2.2 am_star_zero) ay
    (am_zero_right w (ad_axis w ay))⟩

/-- Read a label's diagonal by sampling its output at both points
    of a unit frame. Reversing both comparisons conjugates the outputs. -/
theorem particle_diagonal_basis_sum (w : rw_marked Q e o f M D₀ P)
    (basis : PlaneFrame Q e o e x y) (xu : ap_value Q e o x u a)
    (yu : ap_value Q e o y u b) (pa : NormAt Q e o a p)
    (qb : NormAt Q e o b q) (sum : IntrinsicSum Q p q n) : ap_value Q e o u u n := by
  obtain ⟨c,ac,cp⟩ := pa
  obtain ⟨d,bd,dq⟩ := qb
  have ca := am_star_rev w ac
  have db := am_star_rev w bd
  have frame := particle_frame_restore w basis (ap_swap w xu ac) (ap_swap w yu bd)
  exact particle_frame_comparison w basis frame frame ca db
    (aq_comm w cp (am_star_axis w ca)) (aq_comm w dq (am_star_axis w db)) sum

/-- At a unit perpendicular to v the first output accounts for
    the entire diagonal. At its companion the first output contributes
    the same square p to the squared length of u and to the balance p + V = 1. -/
theorem particle_diagonal_basis_split (w : rw_marked Q e o f M D₀ P)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (diag : DiagonalPair Q e o F' G') :
    ∃ p U V, ro_real_square Q e o p ∧ IntrinsicSum Q e p U ∧ IntrinsicSum Q p V e ∧
      ap_value Q e o u u U ∧ ap_value Q e o v v V := by
  obtain ⟨x,xx,xv⟩ := particle_diagonal_basis_perp w v
  obtain ⟨y,basis,_⟩ := frame_complete w xx (am_one_live w)
  obtain ⟨a,xu,_⟩ := ap_total w x u
  obtain ⟨m,⟨h,k,ha,ko,hk⟩,xm⟩ := diag x a o ((first x a).mpr xu) ((second x o).mpr xv)
  have he := am_trans ((rc_add_zero w ((norm_zero w ko).mpr am_refl)).mp hk) (ap_unique w xm xx)
  obtain ⟨b,yu,_⟩ := ap_total w y u
  obtain ⟨c,yv,_⟩ := ap_total w y v
  obtain ⟨n,⟨p,V,pb,Vc,pV⟩,yn⟩ := diag y b c ((first y b).mpr yu) ((second y c).mpr yv)
  obtain ⟨U,hp⟩ := (an_group w).reversible.toProbeSum.total h p
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact ⟨p,U,V,ro_diag w (norm_pair_axis w pb),(ag_rows w he am_refl am_refl).mp hp,
    (ag_rows w am_refl am_refl (ap_unique w yn basis.2.2.1)).mp pV,
    particle_diagonal_basis_sum w basis xu yu ha pb hp,
    particle_diagonal_basis_sum w basis xv yv ⟨o,am_star_zero,am_zero_left⟩ Vc (zero V).1⟩

/-- Reversing the labels gives V = 1 + r. Thus the two squares
    r and p sum to zero and both labels have unit diagonal. Testing
    the first label itself now leaves zero for the mixed reading. -/
theorem particle_diagonal_basis (w : rw_marked Q e o f M D₀ P)
    (first : ∀ x a, F' x a ↔ ap_value Q e o x u a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x v a)
    (diag : DiagonalPair Q e o F' G') : PairResolution Q e o F' G' := by
  have swap : DiagonalPair Q e o G' F' := by
    intro x b a gb fa
    obtain ⟨n,⟨p,q,pa,qb,pq⟩,xx⟩ := diag x a b fa gb
    exact ⟨n,⟨q,p,qb,pa,an_swap w pq⟩,xx⟩
  obtain ⟨p,U,V,pp,ep,pV,uu,vv⟩ := particle_diagonal_basis_split w first second diag
  obtain ⟨r,W,_,pr,er,_,vw,_⟩ := particle_diagonal_basis_split w second first swap
  have law := an_group w
  have zero := law.reversible.toProbeSum.zero (ra_origin w)
  obtain ⟨s,rp⟩ := law.reversible.toProbeSum.total r p
  have Wp := (ag_rows w (ap_unique w vv vw) am_refl am_refl).mp (an_swap w pV)
  have so := law.cancel (az_rotate w er rp Wp) (zero e).2 am_refl
  obtain ⟨ro,po⟩ := ro_proper w pr pp ((ag_rows w am_refl am_refl so).mp rp)
  have unitU := ap_compat w uu am_refl am_refl (am_rev ((rc_add_zero w po).mp ep))
  have unitV := ap_compat w vw am_refl am_refl (am_rev ((rc_add_zero w ro).mp er))
  obtain ⟨a,uv,_⟩ := ap_total w u v
  obtain ⟨n,⟨h,k,he,ka,hk⟩,un⟩ := diag u e a ((first u e).mpr unitU) ((second u a).mpr uv)
  have eq := norm_unique w he ⟨e,am_star_one,am_one_left⟩
  have ko := law.cancel ((ag_rows w eq am_refl am_refl).mp hk) (zero e).2 (ap_unique w un unitU)
  have perp := ap_compat w uv am_refl am_refl ((norm_zero w ka).mp ko)
  exact particle_frame_resolves w ⟨u,v,⟨am_one_live w,unitU,unitV,perp⟩,first,second⟩

#print axioms particle_diagonal_basis_perp
#print axioms particle_diagonal_basis_sum
#print axioms particle_diagonal_basis_split
#print axioms particle_diagonal_basis
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
