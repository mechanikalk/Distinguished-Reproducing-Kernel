import ParticleCovarianceReturn

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

variable {X : Type} {Q M D₀ P : X → X → Prop}
variable {K L Φ : X → X → X → Prop}
variable {e o f r t : X}
variable {F' G' A' B' : X → X → Prop}

/-- Multiplying a slice by the first label gives a quadratic.
    Its coefficients on the square and the mixed product are the
    two frame readings of that same slice, including blank readings. -/
theorem particle_probe_slice (w : rw_marked Q e o f M D₀ P)
    (kc : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (lp : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (two : IntrinsicSum Q e e r) (three : IntrinsicSum Q r e t)
    (select : ∀ Φ, Coupling Q e o t K Φ ↔
      (∀ y, PowerSpace Q e o K e (fun x z => Φ x y z)) ∧
      (∀ x, PowerSpace Q e o K r (Φ x)))
    (first : ∀ x a, F' x a ↔ ap_value Q e o x e a)
    (second : ∀ x a, G' x a ↔ ap_value Q e o x f a)
    (pf : PowerSpace Q e o K e F') (pa : PowerSpace Q e o K r A')
    (pb : PowerSpace Q e o K r B')
    (ff : SectionProduct Q e o F' F' A') (fg : SectionProduct Q e o F' G' B')
    (coupled : Coupling Q e o t K Φ) (y d h : X) (yd : Φ e y d) (yh : Φ f y h) :
    ∃ C', PowerSpace Q e o K r C' ∧ SectionProduct Q e o F' (fun x z => Φ x y z) C' ∧
      ∀ D', PowerSpace Q e o K r D' → SectionProduct Q e o F' (fun x z => Φ x y z) D' →
        Equivalent D' (SectionAdd Q (SectionScale Q e o d A') (SectionScale Q e o h B')) := by
  have slice := ((select Φ).mp coupled).1 y
  obtain ⟨C',pc,fc⟩ := particle_product_make w kc two three pf slice
  refine ⟨C',pc,fc,?_⟩
  intro D' pd prod x z
  have rd := particle_section_aligned w kc (coupled.2.1 e) yd
  have rh := particle_section_aligned w kc (coupled.2.1 f) yh
  have linear := (particle_power_space w kc lp r).2.1
  have mix := linear.2 _ _ (linear.1 d A' rd pa) (linear.1 h B' rh pb)
  have pg := (particle_primitive_label w kc two three).mpr ⟨f,second⟩
  obtain ⟨a,fa⟩ := (particle_span w kc two three pf.1 x).1
  obtain ⟨b,gb⟩ := (particle_span w kc two three pg.1 x).1
  obtain ⟨i,ai⟩ := (particle_span w kc two three pa.1 x).1
  obtain ⟨j,bj⟩ := (particle_span w kc two three pb.1 x).1
  obtain ⟨u,da,_⟩ := am_total w rd a
  obtain ⟨v,hb,_⟩ := am_total w rh b
  obtain ⟨s,uv⟩ := (an_group w).reversible.toProbeSum.total u v
  have xy := (particle_coupling_expand w kc lp two three select first second coupled x y s).mpr
    ⟨a,b,fa,gb,u,v,⟨d,yd,aq_comm w da (particle_section_aligned w kc pf.1 fa)⟩,
      ⟨h,yh,aq_comm w hb (particle_section_aligned w kc pg.1 gb)⟩,uv⟩
  obtain ⟨p,di,_⟩ := am_total w rd i
  obtain ⟨q,hj,_⟩ := am_total w rh j
  have au := raq_cross w da (ff x a a i fa fa ai) di
  have av := raq_cross w hb (fg x a b j fa gb bj) hj
  have forward : ∀ l, D' x l →
      SectionAdd Q (SectionScale Q e o d A') (SectionScale Q e o h B') x l :=
    fun l dl => ⟨p,q,⟨i,ai,di⟩,⟨j,bj,hj⟩,ag_distrib w uv au av (prod x a s l fa xy dl)⟩
  refine ⟨forward z,?_⟩
  intro mz
  obtain ⟨l,dl⟩ := (particle_span w kc two three pd.1 x).1
  exact particle_section_rows w kc pd.1 dl
    (particle_section_single w kc two three mix.1 (forward l dl) mz)

#print axioms particle_probe_slice
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
