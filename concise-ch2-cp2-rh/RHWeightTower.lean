import RHFirstResponse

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
variable {A B C E F G H I J S T U V W Y Z : X}
variable {R S : X → X → Prop} {sign : Bool} {N : X}

/-- On the open ball we use genuine reciprocals. -/
def InverseEntry (Q : X → X → Prop) (e o x y v : X) :=
  ∃ a, hs_pair Q e o false e x e y a ∧ am_mul Q e o a v e

theorem inverse_entry_single (w : rw_marked Q e o f M D P)
    (h : InverseEntry Q e o x y u) (g : InverseEntry Q e o x y v) : SameRow Q u v := by
  obtain ⟨a,ha,au⟩ := h
  obtain ⟨b,hb,bv⟩ := g
  have av := am_move w bv (hs_unique w hb ha) am_refl am_refl
  have na := fun z => am_one_live w ((am_zero w au).mpr (.inl z))
  exact (am_cancel w na au av).mpr am_refl

def Tower (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop) :=
  (∀ x y k l m a b c, WeightAt Q e o K k x y a → WeightAt Q e o K l x y b →
    IntrinsicSum Q k l m → (WeightAt Q e o K m x y c ↔ am_mul Q e o a b c)) ∧
  (∀ x y u t, Amplitude Q e o K x y u → NormAt Q e o u t →
    (∀ k, rc_count Q e o k → ∃ v n, Amplitude Q e o (WeightAt Q e o K k) x y v ∧
      NormAt Q e o v n ∧ rpow_at Q e o u k v ∧ rpow_at Q e o t k n ∧
      ∀ a, Amplitude Q e o (WeightAt Q e o K k) x y a ↔ a = v) ∧
    ∀ k l m a b c, rc_count Q e o k → rc_count Q e o l → IntrinsicSum Q k l m →
      Amplitude Q e o (WeightAt Q e o K k) x y a →
      Amplitude Q e o (WeightAt Q e o K l) x y b →
      (Amplitude Q e o (WeightAt Q e o K m) x y c ↔ am_mul Q e o a b c)) ∧
  ∀ x F k a, EdgeWord Q e o x x F → rc_count Q e o k → F (Amplitude Q e o K) a →
    ∃ b, F (Amplitude Q e o (WeightAt Q e o K k)) b ∧ rpow_at Q e o a k b ∧
      ∀ c, F (Amplitude Q e o (WeightAt Q e o K k)) c → b = c

theorem tower_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (single : ∀ i j a b, K i j a → K i j b → SameRow Q a b) : Tower Q e o K := by
  refine ⟨fun _ _ _ _ _ _ _ _ => weight_add w single,?_,
    fun _ _ _ _ => weight_word w pin single⟩
  intro x y u t h ut
  refine ⟨?_,fun _ _ _ _ _ _ => weight_amplitude_add w pin single h⟩
  intro k ck
  obtain ⟨v,rv,uv,_⟩ := rpow_total w (amplitude_axis w h) ck
  obtain ⟨n,vn⟩ := scalar_norm w rv
  have hv := weight_lift w h uv
  exact ⟨v,n,hv,vn,uv,weight_norm w ut uv vn,fun _ => ⟨fun ha => amplitude_unique w pin
    (fun i j _ _ => weight_single (x:=i) (y:=j) w single) ha hv,
    fun z => by cases z; exact hv⟩⟩

/-- Both signed generators come from the original affine forms. The
    compact one allows mixed zero. The other has no pole on ball pairs. -/
theorem tower_bases (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e) (x y : X) :
    (∃ q t u, hs_read Q e o true e x e y q t ∧
      Amplitude Q e o (fun i j => hs_pair Q e o true e i e j) x y u ∧ NormAt Q e o u t) ∧
    (rball Q e o x → rball Q e o y →
      ∃ q t u v n, hs_read Q e o false e x e y q t ∧
        Amplitude Q e o (fun i j => hs_pair Q e o false e i e j) x y u ∧ NormAt Q e o u t ∧
        Amplitude Q e o (InverseEntry Q e o) x y v ∧ am_mul Q e o u v e ∧
        NormAt Q e o v n ∧ am_mul Q e o t n e) := by
  obtain ⟨q,t,h⟩ := hs_affine_compact w x y
  obtain ⟨u,hu,ut⟩ := shell_value w pin h (fun _ => compact_positive w) (fun _ => compact_positive w)
  refine ⟨⟨q,t,u,h,hu,ut⟩,?_⟩
  intro bx by'
  obtain ⟨s,r,g,nr,_⟩ := hs_affine_ball w bx by'
  obtain ⟨a,ha,ar⟩ := shell_value w pin g (fun _ d => (hs_ball w d).mp bx)
    (fun _ d => (hs_ball w d).mp by')
  obtain ⟨v,n,hv,av,vn,rn⟩ := inverse_amplitude (L:=InverseEntry Q e o) w
    (fun _ _ b _ h inv => ⟨b,h,inv⟩) ha ar nr
  exact ⟨s,r,a,v,n,g,ha,ar,hv,av,vn,rn⟩

#print axioms InverseEntry
#print axioms inverse_entry_single
#print axioms Tower
#print axioms tower_laws
#print axioms tower_bases
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
