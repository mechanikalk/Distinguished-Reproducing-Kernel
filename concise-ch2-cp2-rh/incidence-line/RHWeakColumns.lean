import RHWeakAction

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d h i j k m n p q r u v x y z : X}

variable {S : X → Prop} {K L : X → X → X → Prop} {g l : X}

variable {A B C E G H I J N U V W Y Z : X}

variable {B₁ B₂ B₃ : X → X → X → Prop}
variable {ξ η μ ν α β γ δ : X}
variable {T T' : X → X → (X → X → X → Prop) → Prop}

/-- Recover a simultaneous column calculation from every comparison
    string. Each edge can be read from its own four cells. -/
theorem columns_of_string (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (path : WeakString Q e o K L i d q T) :
    ∃ u h v g, Columns Q e o (Gaussian Q e o i) K L z q u h v g ∧
      RepresentsForm Q e o q u h v g T := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  have rz := am_closed w dd (ad_axis w dd)
  suffices WeakString Q e o K L i d q T ∧
    ∃ u h v g, Columns Q e o (Gaussian Q e o i) K L z q u h v g ∧
      RepresentsForm Q e o q u h v g T from this.2
  refine path (fun q T => WeakString Q e o K L i d q T ∧
    ∃ u h v g, Columns Q e o (Gaussian Q e o i) K L z q u h v g ∧
      RepresentsForm Q e o q u h v g T) ?_ ?_
  · intro p b cov pe
    have he := (unit_one w hi).1
    have hp := (weak_quotient w hi he (am_one_live w) cov pe).1
    obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
    have edge := residual_prime_edge w hi eq k' l' hp he (am_one_live w) pe pn
    have rn := (norm_pair_axis w pn).1
    have init : Columns Q e o (Gaussian Q e o i) K L z e e e o e := fun _ start _ => start
    obtain ⟨u,h,one⟩ := norm_step_total w rz rn e e
    obtain ⟨v,g,two⟩ := norm_step_total w rz rn o e
    exact ⟨weak_start cov pe,u,h,v,g,columns_step init edge one two,
      represents_start w k' l' dd pn pe one two⟩
  rintro q U p b ⟨path,u,h,v,g,col,rep⟩ cov pq
  obtain ⟨hq,nq⟩ := string_mark w hi path
  have hp := (weak_quotient w hi hq nq cov pq).1
  obtain ⟨n,pn,_⟩ := gaussian_norm w hi hp.1
  have rn := (norm_pair_axis w pn).1
  have edge := residual_prime_edge w hi eq k' l' hp hq nq pq pn
  obtain ⟨x,j,one⟩ := norm_step_total w rz rn u h
  obtain ⟨y,k,two⟩ := norm_step_total w rz rn v g
  exact ⟨weak_append path cov pq,x,j,y,k,columns_step col edge one two,
    represents_append w hi k' l' dd path rep pn pq one two⟩

/-- Conversely every nonempty calculation has a string of the same
    immediate inclusions. The empty calculation is kept explicit. -/
theorem string_of_columns (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (dd : am_mul Q e o d d z) (col : Columns Q e o (Gaussian Q e o i) K L z q u h v g) :
    (q=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨
      ∃ T, WeakString Q e o K L i d q T ∧ RepresentsForm Q e o q u h v g T := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  refine col (fun q u h v g => (q=e ∧ u=e ∧ h=e ∧ v=o ∧ g=e) ∨
    ∃ T, WeakString Q e o K L i d q T ∧ RepresentsForm Q e o q u h v g T)
    (.inl ⟨rfl,rfl,rfl,rfl,rfl⟩) ?_
  intro q u h v g b n x j y k ih edge one two
  obtain ⟨_,_,p,hp,pq,pn⟩ := gap_count w hi eq k' l' edge
  obtain ⟨_,_,⟨_,cov,_⟩,_⟩ := edge
  apply Or.inr
  rcases ih with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨T,path,rep⟩
  · exact ⟨_,weak_start cov pq,represents_start w k' l' dd pn pq one two⟩
  exact ⟨_,weak_append path cov pq,represents_append w hi k' l' dd path rep pn pq one two⟩

/-- Determinant, scalar domains and reality along the very same path.
    The last implication will only be used to exclude a blank midpoint. -/
theorem weak_columns_area (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (col : Columns Q e o (Gaussian Q e o i) K L z q u h v g) :
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    (am_star Q e o z z → am_star Q e o g g ∧ am_star Q e o v v) ∧
    ∃ l, ro_positive Q e o l ∧ Area Q e o u h v g l := by
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  refine col (fun _ u h v g =>
    Aligned Q e u ∧ Aligned Q e h ∧ Aligned Q e v ∧ Aligned Q e g ∧
    (am_star Q e o z z → am_star Q e o g g ∧ am_star Q e o v v) ∧
    ∃ l, ro_positive Q e o l ∧ Area Q e o u h v g l)
    ⟨am_unit,am_unit,am_null w,am_unit,fun _ => ⟨am_star_one,am_star_zero⟩,
      e,ro_unit w,e,o,am_one_left,am_zero_left,(zero e).1⟩ ?_
  rintro q u h v g b n x j y k ⟨ru,rh,rv,rg,real,l,pl,area⟩ edge one two
  have pn := (residual_edge w hi eq k' l' edge).1
  have sn := ro_self w pn.1
  obtain ⟨rx,rj⟩ := norm_step_axes w ru rh one
  obtain ⟨ry,rk⟩ := norm_step_axes w rv rg two
  obtain ⟨a,nl,_⟩ := am_total w (am_star_axis w sn) l
  refine ⟨rx,rj,ry,rk,?_,a,⟨ro_product w pn.1 pl.1 nl,aq_live w nl pn.2 pl.2⟩,
    area_step w ru rh rv rg one two area nl⟩
  intro sz
  obtain ⟨sg,sv⟩ := real sz
  obtain ⟨_,_,zv,gk,nv,ny⟩ := two
  have sk := ap_star_add w sg (ac_star_product w sz sv zv zv) gk gk
  exact ⟨sk,ap_star_add w (ac_star_product w sn sv nv nv) sk ny ny⟩

/-- A zero trace cannot be hidden by a zero upper-right entry.
    Otherwise the position vanishes after the first pass. Its positive
    work forces z to be real, and the determinant would be −g². -/
theorem weak_midpoint_live (w : rw_marked Q e o f M D P)
    (hi : Turn Q e o i)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rz : Aligned Q e z) (col : Columns Q e o (Gaussian Q e o i) K L z q u h v g)
    (tr : Diagonal Q u v g o) : ¬ SameRow Q v o := by
  intro vo
  obtain ⟨d,dg,od⟩ := tr
  have du := (rc_add_zero w (am_refl (x:=o))).mp (an_swap w od)
  have ug := (ag_rows w du am_refl vo).mp dg
  have eq : ∀ x, Gaussian Q e o i x ↔ Gaussian Q e o i x := fun _ => Iff.rfl
  obtain ⟨_,_,alt,_⟩ := residual_columns w hi eq k' l' rz col
  rcases alt with ⟨ue,_,ge⟩|bal
  · subst u g
    exact ri_two_live w ug am_refl
  obtain ⟨_,_,_,rg,real,l,pl,A,B,mul,vh,area⟩ := weak_columns_area w hi k' l' col
  have sg := (real (energy_close w rz bal vo).1).1
  have la := (rc_add_zero w ((am_zero w vh).mpr (.inl vo))).mp (an_swap w area)
  obtain ⟨c,gg,_⟩ := am_total w rg g
  have ac := ad_right w (an_group w) ug mul gg am_zero_left
  exact pl.2 (ro_proper w pl.1 ⟨g,sg,gg⟩ ((ag_rows w (am_rev la) am_refl am_refl).mp ac)).1

#print axioms columns_of_string
#print axioms string_of_columns
#print axioms weak_columns_area
#print axioms weak_midpoint_live
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
