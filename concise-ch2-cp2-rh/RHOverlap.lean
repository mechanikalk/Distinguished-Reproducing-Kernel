import RHShellInverse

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
variable {sign : Bool}
variable {A B C E F G H I J N R S T U V W Y Z : X}

/-- The signed power law holds for the overlap itself and for its
    squared modulus. On the compact side orthogonal pairs are included. -/
theorem compact_overlap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z) (read : hs_read Q e o true e x e y q t) :
    ∃ u v n, Amplitude Q e o (fun i j => hs_pair Q e o true e i e j) x y u ∧
      NormAt Q e o u t ∧ hs_cube Q e o u v ∧ (∀ a, Amplitude Q e o K x y a ↔ a = v) ∧
      NormAt Q e o v n ∧ hs_cube Q e o t n := by
  obtain ⟨u,h,ut⟩ := shell_value w pin read (fun _ => compact_positive w) (fun _ => compact_positive w)
  obtain ⟨v,n,k,uv,vn,tn⟩ := cube_amplitude (L:=K) w
    (fun i j _ b ha ab => (k' i j b).mpr ((hs_compact w).mpr ⟨_,ha,ab⟩)) h ut
  exact ⟨u,v,n,h,ut,uv,fun _ => ⟨fun g => amplitude_unique w pin (compact_entries w k').2.1 g k,
    fun z => by cases z; exact k⟩,vn,tn⟩

theorem partner_overlap (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (bx : rball Q e o x) (by' : rball Q e o y) (read : hs_read Q e o false e x e y q t) :
    ∃ u r v m n, Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x y u ∧
      NormAt Q e o u t ∧ hs_cube Q e o u r ∧ am_mul Q e o r v e ∧
      (∀ a, Amplitude Q e o L x y a ↔ a = v) ∧
      NormAt Q e o v n ∧ hs_cube Q e o t m ∧ am_mul Q e o m n e := by
  obtain ⟨u,h,ut⟩ := shell_value w pin read (fun _ d => (hs_ball w d).mp bx)
    (fun _ d => (hs_ball w d).mp by')
  let B' := fun i j b => ∃ a, hs_pair Q e o false e i e j a ∧ hs_cube Q e o a b
  obtain ⟨r,m,g,ur,rm,tm⟩ := cube_amplitude (L:=B') w (fun _ _ a _ h c => ⟨a,h,c⟩) h ut
  obtain ⟨d,ed,nd,_⟩ := ball_minimum w bx by' read
  have pt := ro_rise w nd (ro_unit w) (an_swap w ed)
  have lift : ∀ i j a b, B' i j a → am_mul Q e o a b e → L i j b := by
    rintro i j a b ⟨c,hc,ca⟩ ab
    exact (l' i j b).mpr ((hs_partner w).mpr ⟨c,a,hc,ca,.inr ab⟩)
  obtain ⟨v,n,k,rv,vn,mn⟩ := inverse_amplitude w lift g rm (cube_positive w tm pt).2
  exact ⟨u,r,v,m,n,h,ut,ur,rv,fun _ => ⟨fun f' => amplitude_unique w pin
    (partner_entries w l').2.1 f' k,fun z => by cases z; exact k⟩,vn,tm,mn⟩

#print axioms compact_overlap
#print axioms partner_overlap
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
