import RHZonalFlux
import RHZonalTermination

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C E F G U V W Z : X × X}
variable {R S : (X × X) → (X × X) → Prop} {T : X → X → Prop}


/-- A total relation satisfying the flux law has exactly the recursively
    constructed coefficients, even if it was allowed to have many outputs. -/
theorem zresponse_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rl : Aligned Q e l) (law : ZResponse Q e o K L l T) (j a : X) :
    T j a ↔ ZCoeff Q e o l j a := by
  have sub : ∀ i, rc_count Q e o i → ∀ x, T i x → ZCoeff Q e o l i x := by
    intro i hi
    refine rc_induct hi (fun i => ∀ x, T i x → ZCoeff Q e o l i x) ?_ ?_
    · intro u uo x hx
      have eq := pin (rw_exact pin (am_null w)) uo
      subst u
      have eq' := (zonal_unit w pin k' l').1.mp ((law.1 x).mp hx).1
      subst x
      exact zcoeff_first
    intro u v hu ih uv y hy
    obtain ⟨x,hx⟩ := law.2.2.1 u hu
    exact zcoeff_next hu (law.2.1 _ _ hy).2 (ih x hx)
      ((zflux_iff w hu rl).mp (law.2.2.2 u v x y hx hy uv))
  refine ⟨fun ha => sub j (law.2.1 _ _ ha).1 a ha,?_⟩
  intro path
  have hj := zcoeff_count path
  obtain ⟨x,hx⟩ := law.2.2.1 j hj
  have eq := zcoeff_single w pin path (sub j hj x hx)
  subst x
  exact hx

/-- Exact support degree n expressed without a spectral parameter. -/
def ZDegree (Q : X → X → Prop) (e o n : X) (A : X → X → Prop) :=
  (∃ a, A n a ∧ ¬ SameRow Q a o) ∧
  ∀ j a, A j a → (¬ Within Q e o j n) → SameRow Q a o

/-- The top two readings force the eigenvalue. The converse supplies
    the entire support, with no holes below the leading coefficient. -/
theorem zdegree_iff (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (rl : Aligned Q e l) (hn : rc_count Q e o n) :
    ZDegree Q e o n (ZCoeff Q e o l) ↔ ZLabel Q e o n l := by
  constructor
  · rintro ⟨⟨a,path,na⟩,cut⟩
    obtain ⟨k,nk⟩ := (an_group w).reversible.toProbeSum.total n e
    obtain ⟨b,rb,step⟩ := zstep_total w rl hn (zcoeff_axis path) nk
    have zero := cut k b (zcoeff_next hn rb path step)
      (fun kn => ((within_succ_iff w pin hn hn nk).mp kn).2 rfl)
    exact ((zstep_zero w pin hn step).mp zero).resolve_left na
  intro label
  obtain ⟨a,path⟩ := zcoeff_total w pin rl hn
  exact ⟨⟨a,path,(zcoeff_support w pin hn label path).mpr
    ⟨o,rc_null am_refl,(rc_add_zero w am_refl).mpr am_refl⟩⟩,
    fun _ _ p => (zcoeff_cut w pin hn label p).mpr⟩

theorem zresponse_degree (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (rl : Aligned Q e l) (hn : rc_count Q e o n) (law : ZResponse Q e o K L l T) :
    ZDegree Q e o n T ↔ ZLabel Q e o n l := by
  have eq := zresponse_unique w pin k' l' rl law
  refine Iff.trans ?_ (zdegree_iff w pin rl hn)
  constructor
  · rintro ⟨⟨a,ha,na⟩,cut⟩
    exact ⟨⟨a,(eq _ _).mp ha,na⟩,fun j x hx => cut j x ((eq _ _).mpr hx)⟩
  rintro ⟨⟨a,ha,na⟩,cut⟩
  exact ⟨⟨a,(eq _ _).mpr ha,na⟩,fun j x hx => cut j x ((eq _ _).mp hx)⟩

#print axioms zresponse_unique
#print axioms ZDegree
#print axioms zdegree_iff
#print axioms zresponse_degree
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
