import LabelFibre

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D P : X → X → Prop} {e o f : X}

/-- For a nontrivial cube root z of one, (1 + z)² = z. Compare this
with u² = −v. The bases sum to one or their difference v + z vanishes. -/
theorem label_cube_ratio (w : rw_marked Q e o f M D P) {u v r s z : X}
    (pair : SixthPair Q e o u v)
    (ur : IntrinsicSum Q u r o) (vs : IntrinsicSum Q v s o)
    (cube : hs_cube Q e o z e) :
    SameRow Q z e ∨ SameRow Q z r ∨ SameRow Q z s := by
  rcases hs_row_cases w z e with eq|ne
  · exact .inl eq
  have g := an_group w
  have add := g.reversible.toProbeSum.total
  have zero := g.reversible.toProbeSum.zero (ra_origin w)
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨k,ez⟩ := add e z
  have kk := hs_equal_cubes w one cube (fun h => ne (am_rev h)) am_refl ez am_one_left
  obtain ⟨t,uk⟩ := add u k
  rcases hs_row_cases w e t with et|nt
  · have kv := g.cancel uk pair.2.1 (am_rev et)
    exact .inr (.inl (g.cancel ez (ro_back w (an_swap w pair.2.1) ur) kv))
  obtain ⟨p,vz⟩ := add v z
  have up := az_rotate w pair.2.1 vz ez
  have sp := az_rotate w (an_swap w vs) vz (zero z).1
  have po := hs_square_gap w kk (sixth_square w pair vs) up sp uk nt
  exact .inr (.inr (am_rev ((rc_add_zero w po).mp sp)))

/-- Starting from a root x, cover the fibre by x, −ux and −vx.
When x is zero the first representative alone suffices. -/
theorem label_cube_cover (w : rw_marked Q e o f M D P) {x k : X}
    (xk : hs_cube Q e o x k) :
    ∃ b c, Aligned Q e b ∧ Aligned Q e c ∧
      ∀ y, hs_cube Q e o y k → SameRow Q y x ∨ SameRow Q y b ∨ SameRow Q y c := by
  obtain ⟨rx,rk⟩ := cube_input w xk
  obtain ⟨u,v,pair⟩ := sixth_pair w
  obtain ⟨r,ur⟩ := (an_group w).reversible.onto u o
  obtain ⟨s,vs⟩ := (an_group w).reversible.onto v o
  obtain ⟨b,xb,_⟩ := am_total w rx r
  obtain ⟨c,xc,_⟩ := am_total w rx s
  have rb := am_closed w xb (az_diff_axis w (ad_axis w pair.2.2) (am_null w) ur)
  have rc := am_closed w xc (az_diff_axis w pair.1 (am_null w) vs)
  refine ⟨b,c,rb,rc,?_⟩
  intro y yk
  rcases ro_cases w x with xo|nx
  · exact .inl (am_trans ((hs_cube_zero w yk).mp ((hs_cube_zero w xk).mpr xo)) (am_rev xo))
  have nk : ¬ SameRow Q k o := fun ko => nx ((hs_cube_zero w xk).mp ko)
  obtain ⟨z,zx⟩ := ap_divide w rx (cube_input w yk).1 nx
  have xz := aq_comm w zx rx
  obtain ⟨q,zq,_⟩ := denominator_cube w (ad_axis w zx)
  obtain ⟨l,kq,_⟩ := am_total w rk q
  obtain ⟨_,yy,yl⟩ := hs_cube_product w xk zq xz kq
  obtain ⟨_,yy',yk'⟩ := yk
  have lk := am_congr w yl yk' am_refl (am_congr w yy yy' am_refl am_refl)
  have qe := (am_cancel w nk kq (am_one_right w rk)).mpr lk
  obtain ⟨p,zz,zp⟩ := zq
  have ze : hs_cube Q e o z e := ⟨p,zz,am_move w zp am_refl am_refl qe⟩
  rcases label_cube_ratio w pair ur vs ze with row|row|row
  · exact .inl (am_congr w xz (am_one_right w rx) am_refl row)
  · exact .inr (.inl (am_congr w xz xb am_refl row))
  exact .inr (.inr (am_congr w xz xc am_refl row))

/-- Undo the shift on the three root representatives and include their
adjoints for the opposite order of the pair. Representatives may repeat. -/
theorem label_roots (w : rw_marked Q e o f M D P) {k a : X}
    (wa : LabelCoefficients Q e o k a) :
    ∃ b c d g h j, Aligned Q e b ∧ Aligned Q e c ∧ Aligned Q e d ∧
      Aligned Q e g ∧ Aligned Q e h ∧ Aligned Q e j ∧
      ∀ t, LabelCoefficients Q e o k t →
        SameRow Q t b ∨ SameRow Q t c ∨ SameRow Q t d ∨
        SameRow Q t g ∨ SameRow Q t h ∨ SameRow Q t j := by
  have hit : ∃ b, ac_shift Q e o b k := by
    rcases wa.2 with direct|⟨b,_,other⟩
    · exact ⟨a,direct⟩
    exact ⟨b,other⟩
  obtain ⟨b,x,i,eb,xx,xi⟩ := hit
  have xk : hs_cube Q e o x k := ⟨i,xx,xi⟩
  obtain ⟨y,z,ry,rz,cover⟩ := label_cube_cover w xk
  have grp := an_group w
  obtain ⟨c,ec⟩ := grp.reversible.onto e y
  obtain ⟨d,ed⟩ := grp.reversible.onto e z
  have rb := az_diff_axis w am_unit (cube_input w xk).1 eb
  have rc := az_diff_axis w am_unit ry ec
  have rd := az_diff_axis w am_unit rz ed
  obtain ⟨g,rg,bg,_⟩ := am_star_total w rb
  obtain ⟨h,rh,ch,_⟩ := am_star_total w rc
  obtain ⟨j,rj,dj,_⟩ := am_star_total w rd
  have shifted : ∀ t, ac_shift Q e o t k →
      SameRow Q t b ∨ SameRow Q t c ∨ SameRow Q t d := by
    rintro t ⟨p,q,et,pp,pq⟩
    rcases cover p ⟨q,pp,pq⟩ with row|row|row
    · exact .inl (grp.cancel et eb row)
    · exact .inr (.inl (grp.cancel et ec row))
    exact .inr (.inr (grp.cancel et ed row))
  refine ⟨b,c,d,g,h,j,rb,rc,rd,rg,rh,rj,?_⟩
  rintro t ⟨_,direct|⟨p,tp,other⟩⟩
  · rcases shifted t direct with row|row|row
    · exact .inl row
    · exact .inr (.inl row)
    exact .inr (.inr (.inl row))
  refine .inr (.inr (.inr ?_))
  have pt := am_star_rev w tp
  rcases shifted p other with row|row|row
  · exact .inl (am_star_congr w pt bg row)
  · exact .inr (.inl (am_star_congr w pt ch row))
  exact .inr (.inr (am_star_congr w pt dj row))

#print axioms label_roots
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
