import ThermalIteration

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {K L : X → X → X → Prop}
variable {e o f a b c d h i j k l m n p q r s t u v x y z : X}

variable {g A B C E F G H I J N R S T U V W Y Z : X}

/-- Take the b-fold product of a measured shell and multiply its
    entries by the a-th power of the original amplitude. No sign,
    convergence condition or temperature cutoff enters this test. -/
def WeightedStep (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (a b x y q R S V : X) : Prop :=
  ∃ h t d c j H T E C J p u v,
    ShellRow Q e o K L x h t d c j ∧ ShellRow Q e o K L y H T E C J ∧
    Amplitude Q e o K x o p ∧ Amplitude Q e o K y o u ∧ hs_read Q e o true e y e o q T ∧
    rpow_at Q e o h b H ∧ rpow_at Q e o t b T ∧ rpow_at Q e o d b E ∧
    rpow_at Q e o c b C ∧ rpow_at Q e o p b u ∧ rpow_at Q e o p a v ∧
    am_mul Q e o v E R ∧ am_mul Q e o v C S ∧ am_mul Q e o v J V

theorem thermal_step_exists (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (ca : rc_count Q e o a) (cb : rc_count Q e o b) (x : X) :
    ∃ y q R S V, WeightedStep Q e o K L a b x y q R S V := by
  obtain ⟨d,kd,_⟩ := (compact_entries w k').2.2 x
  obtain ⟨h,t,c,j,rx,_⟩ := thermal_probe w k' l' kd
  obtain ⟨p,px⟩ := (thermal_amplitude w k' kd).1
  obtain ⟨y,H,T,E,C,J,u,ry,uy,hb,tb,db,cb',pb⟩ := thermal_repeat w k' l' rx px cb
  obtain ⟨q,qt⟩ := ry.2.1
  obtain ⟨v,rv,pa,_⟩ := rpow_total w pb.1 ca
  obtain ⟨R,ve,_⟩ := am_total w rv E
  obtain ⟨S,vc,_⟩ := am_total w rv C
  obtain ⟨V,vj,_⟩ := am_total w rv J
  exact ⟨y,q,R,S,V,h,t,d,c,j,H,T,E,C,J,p,u,v,rx,ry,px,uy,qt,hb,tb,db,cb',pb,pa,ve,vc,vj⟩

/-- The cleared power of V is exactly the amplitude observable
    at the b-fold point, including the case of a zero shell. -/
theorem thermal_cleared (w : rw_marked Q e o f M D P)
    (pb : rpow_at Q e o p b u) (pa : rpow_at Q e o p a v)
    (vj : am_mul Q e o v j V) (rj : Aligned Q e j) :
    ∃ W A B, rpow_at Q e o V b W ∧ rpow_at Q e o j b A ∧
      rpow_at Q e o u a B ∧ am_mul Q e o A B W := by
  have ca := rpow_count pa
  have cb := rpow_count pb
  obtain ⟨l,ab,_⟩ := am_total w (am_star_axis w (rc_self w ca)) b
  obtain ⟨A,ra,jb,_⟩ := rpow_total w rj cb
  obtain ⟨B,_,ua,_⟩ := rpow_total w (rpow_axis w pb) ca
  obtain ⟨U,_,vb,_⟩ := rpow_total w (rpow_axis w pa) cb
  have ub := rpow_congr w (thermal_iterate w pa vb ab)
    (thermal_iterate w pb ua (aq_comm w ab (am_star_axis w (rc_self w cb)))) am_refl am_refl
  obtain ⟨W,aw,_⟩ := am_total w ra B
  have au := am_move w aw am_refl (am_rev ub) am_refl
  exact ⟨W,A,B,(rpow_product w (aq_comm w vj rj) jb vb).mpr au,jb,ua,aw⟩

/-- Every non-origin input has diagonal strictly above the unit. -/
theorem thermal_above (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (nx : ¬ SameRow Q x o) (kd : K x x d) : ro_less Q e o e d := by
  obtain ⟨h,plus,cube⟩ := (hs_compact w).mp ((k' _ _ _).mp kd)
  obtain ⟨r,xx,_⟩ := ap_total w x x
  have er := (shell_equations (m:=o) w xx).1.mp plus
  have one : hs_cube Q e o e e := ⟨e,am_one_left,am_one_left⟩
  obtain ⟨g,eg,ng,gz⟩ := cube_loss w (ro_unit w).1 (compact_positive w plus) one cube er (ro_diag w xx)
  exact ⟨g,⟨ng,fun go => nx ((ah_anisotropic w xx).mp (gz.mp go))⟩,eg⟩

/-- For every nontrivial step the weighted diagonal is below one
    exactly in the range established by the full tail test. -/
theorem thermal_ratio (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o)
    (ed : ro_less Q e o e d) (kd : K x x d) (px : Amplitude Q e o K x o p)
    (db : rpow_at Q e o d b E) (pa : rpow_at Q e o p a v) (ve : am_mul Q e o v E R) :
    ro_less Q e o R e ↔ AmplitudeDecay Q e o K L a b := by
  have ca := rpow_count pa
  have cb := rpow_count db
  obtain ⟨_,_,B,_,_,_,_,bb,cut,_⟩ := thermal_temperature w k' l' ca cb na nb
  have pd := (ro_pos_iff w).mpr (ro_trans w ((ro_pos_iff w).mp (ro_unit w)) ed)
  obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' kd).2 p px
  obtain ⟨U,_,da,_⟩ := rpow_total w db.1 ca
  obtain ⟨W,_,dB,_⟩ := rpow_total w db.1 (count_add w cb cb bb)
  have iff := thermal_square_test w pd pp pg gd bb db pa (aq_comm w ve (rpow_axis w db)) dB da
  refine iff.trans (Iff.trans ?_ cut.symm)
  refine ⟨?_,rpow_increasing w ed dB da⟩
  intro lt
  rcases ro_total w (rc_self w (rpow_count dB)) (rc_self w ca) with eq|ba|ab
  · exact False.elim (ro_strict w lt (rpow_congr w dB da am_refl eq))
  · exact ba
  exact False.elim (ro_reverse w lt (rpow_increasing w ed da dB ab))

/-- The three weighted entries satisfy S+V=R and V=Rq, where q is
    exactly the relative quadrance width of the step. -/
theorem thermal_factors (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (na : ¬ SameRow Q a o) (nb : ¬ SameRow Q b o) (nx : ¬ SameRow Q x o)
    (step : WeightedStep Q e o K L a b x y q R S V) :
    ro_positive Q e o q ∧ ro_positive Q e o S ∧ ro_positive Q e o V ∧
    IntrinsicSum Q S V R ∧ am_mul Q e o R q V ∧
    (ro_less Q e o R e ↔ AmplitudeDecay Q e o K L a b) ∧
    ∃ E J u W A B, K y y E ∧ ResponseShell Q e o L E J ∧ Amplitude Q e o K y o u ∧
      rpow_at Q e o V b W ∧ rpow_at Q e o J b A ∧ rpow_at Q e o u a B ∧ am_mul Q e o A B W := by
  obtain ⟨h,t,d,c,j,H,T,E,C,J,p,u,v,rx,ry,px,uy,read,_,_,db,_,pb,pa,ve,vc,vj⟩ := step
  have kd := rx.2.2.1
  have ky := ry.2.2.1
  have curve := ry.2.2.2.2
  have ed := thermal_above w k' nx kd
  have high := rpow_above w ed db nb
  obtain ⟨_,_,_,_,_,single,pos,_,_⟩ := thermal_bounds w k' l' ky
  have pj := ro_pos_transfer w (pos high) (am_rev ((single J).mp curve))
  obtain ⟨_,hh,hc,cj⟩ := thermal_coefficients w k' l' ry
  have ph := compact_positive w ry.1
  have pc := ro_times w ph ph hh
  have pe := ro_times w ph pc hc
  have pv := rpow_positive w ((thermal_amplitude w k' kd).2 p px).1 pa
  have sv := ag_distrib w cj vc vj ve
  obtain ⟨_,_,_,_,_,_,_,qt,_,_⟩ := zonal_origin w read
  obtain ⟨l,eq,_⟩ := am_total w (rpow_axis w db) q
  have rl := ag_distrib w (an_swap w qt) ry.2.2.2.1 eq (am_one_right w (rpow_axis w db))
  have ej := am_move w eq am_refl am_refl ((an_group w).cancel rl cj am_refl)
  have rq := az_diff_axis w (ad_axis w (am_reverse w (thermal_coefficients w k' l' ry).1))
    am_unit (an_swap w qt)
  have pq : ro_positive Q e o q :=
    ⟨ro_quot w pe.1 pj.1 pe.2 (aq_comm w ej rq),fun qo => pj.2 ((am_zero w ej).mpr (.inr qo))⟩
  obtain ⟨W,A,B,vb,jb,ua,ab⟩ := thermal_cleared w pb pa vj (am_star_axis w (ro_self w pj.1))
  exact ⟨pq,ro_times w pv pc vc,ro_times w pv pj vj,sv,am_compose w ve ej vj,
    thermal_ratio w k' l' na nb ed kd px db pa ve,E,J,u,W,A,B,ky,curve,uy,vb,jb,ua,ab⟩

#print axioms WeightedStep
#print axioms thermal_step_exists
#print axioms thermal_cleared
#print axioms thermal_above
#print axioms thermal_ratio
#print axioms thermal_factors
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
