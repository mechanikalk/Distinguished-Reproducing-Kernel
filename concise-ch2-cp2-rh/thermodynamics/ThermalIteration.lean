import ThermalJoin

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

/-- The positive amplitude of a product is the product of the
    amplitudes. This holds for every choice of the three readings. -/
theorem thermal_amp_mul (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (kd : K x x d) (ka : K y y a) (kE : K z z E) (da : am_mul Q e o d a E)
    (px : Amplitude Q e o K x o p) (qy : Amplitude Q e o K y o q)
    (uz : Amplitude Q e o K z o u) : am_mul Q e o p q u := by
  obtain ⟨pp,g,pg,gd⟩ := (thermal_amplitude w k' kd).2 p px
  obtain ⟨pq,i,qi,ia⟩ := (thermal_amplitude w k' ka).2 q qy
  obtain ⟨pu,l,ul,le⟩ := (thermal_amplitude w k' kE).2 u uz
  obtain ⟨v,pv,_⟩ := am_total w (ad_axis w pg) q
  obtain ⟨n,gi,_⟩ := am_total w (ad_axis w gd) i
  have ne := aq_quad w gd ia gi da am_one_left
  have live := fun h => am_one_live w ((am_zero w ne).mpr (.inr h))
  have nl := (am_cancel w live (am_reverse w ne) (am_reverse w le)).mpr am_refl
  have vv := am_move w (aq_quad w pg qi pv pv gi) am_refl am_refl nl
  have pos := ro_times w pp pq pv
  have vu := (rr_square_split w vv ul).resolve_right (fun vu => pos.2 (ro_proper w pos.1 pu.1 vu).1)
  exact am_move w pv am_refl am_refl vu

/-- The quadrance added in a product is the initial spread times
    the step quadrance. Dividing by the initial spread recovers the
    same step at every starting point. -/
theorem thermal_width (w : rw_marked Q e o f M D P)
    (tx : hs_read Q e o true e x e o q t) (sy : hs_read Q e o true e y e o r s)
    (tz : hs_read Q e o true e z e o u T) (ts : am_mul Q e o t s T) :
    ∃ v, IntrinsicSum Q q v u ∧ am_mul Q e o t r v ∧
      ∀ l, am_mul Q e o t l v ↔ SameRow Q l r := by
  obtain ⟨h,hx⟩ := hs_total w true am_unit am_unit x x
  have th := radial_inverse w hx tx
  have nt := fun h => am_one_live w ((am_zero w th).mpr (.inl h))
  obtain ⟨v,tr,_⟩ := am_total w (ad_axis w ts) r
  obtain ⟨_,_,_,_,_,_,_,qt,_,_⟩ := zonal_origin w tx
  obtain ⟨_,_,_,_,_,_,_,rs,_,_⟩ := zonal_origin w sy
  obtain ⟨_,_,_,_,_,_,_,ut,_,_⟩ := zonal_origin w tz
  have vt := ag_distrib w rs tr ts (am_one_right w (ad_axis w ts))
  exact ⟨v,az_difference w (an_swap w qt) (an_swap w ut) (an_swap w vt),tr,
    fun _ => ⟨fun tl => (am_cancel w nt tl tr).mpr am_refl,
      fun lr => am_move w tr am_refl (am_rev lr) am_refl⟩⟩

/-- The same point realizes the product, the relative quadrance
    increment and the normalized amplitude. -/
theorem thermal_step (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rx : ShellRow Q e o K L x h t d c j) (ry : ShellRow Q e o K L y k s a b i) :
    ∃ z H T E C J, ShellRow Q e o K L z H T E C J ∧
      am_mul Q e o h k H ∧ am_mul Q e o t s T ∧
      am_mul Q e o d a E ∧ am_mul Q e o c b C ∧ ShellOrders Q e o d c j a b i J ∧
      (∀ p q u, Amplitude Q e o K x o p → Amplitude Q e o K y o q →
        Amplitude Q e o K z o u → am_mul Q e o p q u) ∧
      ∀ q r u, hs_read Q e o true e x e o q t → hs_read Q e o true e y e o r s →
        hs_read Q e o true e z e o u T →
        ∃ v, IntrinsicSum Q q v u ∧ am_mul Q e o t r v ∧
          ∀ l, am_mul Q e o t l v ↔ SameRow Q l r := by
  obtain ⟨z,H,T,E,C,J,rz,hk,ts,da,cb,orders⟩ := thermal_join w k' l' rx ry
  refine ⟨z,H,T,E,C,J,rz,hk,ts,da,cb,orders,?_,?_⟩
  · exact fun _ _ _ => thermal_amp_mul w k' rx.2.2.1 ry.2.2.1 rz.2.2.1 da
  exact fun _ _ _ tx sy tz => thermal_width w tx sy tz ts

/-- The origin realizes exponent zero on every channel. -/
theorem thermal_identity (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ShellRow Q e o K L o e e e e o ∧ Amplitude Q e o K o o e := by
  have ko := (k' o o e).mpr (ac_unit w (ap_zero w o)).1
  have rt : DiagonalRoot Q e o K o e := ⟨e,ko,ro_unit w,am_one_left⟩
  obtain ⟨_,_,_,_,_,_,j,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,zero,_,_,⟨_,_,_,_,single⟩,_⟩ := thermal_reading w k' l' ko
  have eq : IntrinsicSum Q e o e := (rc_add_zero w am_refl).mpr am_refl
  have read := (zonal_coordinate (sign:=true) w (ap_zero w o) am_refl eq).mpr
    ⟨am_one_live w,an_swap w eq,am_one_left,am_one_left⟩
  exact ⟨⟨(radial_origin w true o).1,⟨o,read⟩,ko,am_one_left,
    (single o).mpr (am_rev (zero.mpr am_refl))⟩,e,e,e,e,rt,rt,am_one_left,ko,am_one_left⟩

/-- Iterate the actual shell by the recovered count. No choice of
    orbit or arbitrary root extraction is needed. -/
theorem thermal_repeat (w : rw_marked Q e o f M D P)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rx : ShellRow Q e o K L x h t d c j) (px : Amplitude Q e o K x o p)
    (cb : rc_count Q e o b) :
    ∃ y H T E C J u, ShellRow Q e o K L y H T E C J ∧ Amplitude Q e o K y o u ∧
      rpow_at Q e o h b H ∧ rpow_at Q e o t b T ∧ rpow_at Q e o d b E ∧
      rpow_at Q e o c b C ∧ rpow_at Q e o p b u := by
  refine rc_induct cb (fun b =>
    ∃ y H T E C J u, ShellRow Q e o K L y H T E C J ∧ Amplitude Q e o K y o u ∧
      rpow_at Q e o h b H ∧ rpow_at Q e o t b T ∧ rpow_at Q e o d b E ∧
      rpow_at Q e o c b C ∧ rpow_at Q e o p b u) ?_ ?_
  · intro n no
    obtain ⟨rz,amp⟩ := thermal_identity w k' l'
    obtain ⟨ht,hh,hc,_⟩ := thermal_coefficients w k' l' rx
    have rc := am_closed w hh (ad_axis w hh)
    have pp := ((thermal_amplitude w k' rx.2.2.1).2 p px).1
    exact ⟨o,e,e,e,e,o,e,rz,amp,rpow_null (ad_axis w hh) no am_refl,
      rpow_null (ad_axis w (am_reverse w ht)) no am_refl,rpow_null (am_closed w hc rc) no am_refl,
      rpow_null rc no am_refl,rpow_null (am_star_axis w (ro_self w pp.1)) no am_refl⟩
  rintro n m _ ⟨y,k,s,a,v,i,q,ry,py,hn,tn,dn,cn,pn⟩ nm
  obtain ⟨z,H,T,E,C,J,rz,hk,ts,da,cv,_,mul,_⟩ := thermal_step w k' l' rx ry
  obtain ⟨u,pz⟩ := (thermal_amplitude w k' rz.2.2.1).1
  exact ⟨z,H,T,E,C,J,u,rz,pz,rpow_succ hn nm hk,rpow_succ tn nm ts,rpow_succ dn nm da,
    rpow_succ cn nm cv,rpow_succ pn nm (mul _ _ _ px py pz)⟩

#print axioms thermal_amp_mul
#print axioms thermal_width
#print axioms thermal_step
#print axioms thermal_identity
#print axioms thermal_repeat
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
