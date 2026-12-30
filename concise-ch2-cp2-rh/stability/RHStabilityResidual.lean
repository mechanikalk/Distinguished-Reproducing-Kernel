import RHStabilityUnion
import RHRepeatMirror
import RHChartInvariants
import RHNorm


set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v w x y z : X}
variable {K L : X → X → X → Prop} {g h : X} {sign : Bool}
variable {A B C E F U V W Z : X × X}
variable {ι : Type} {I J : ι → Prop} {α β : ι} {Y : ι → X × X}
variable {H G : (ι → X → Prop) → X → Prop}
variable {N : ι → ι → X → Prop}

variable {R S : (X × X) → (X × X) → Prop} {Y₁ Y₂ Z₁ Z₂ : ι → X}

/-- Read the actual conjugate on the reverse edge of the normalized
    partner kernel. The square roots at the endpoints merely switch order. -/
theorem locality_reverse (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : Amplitude Q e o L x y a) (ab : am_star Q e o a b) :
    Amplitude Q e o L y x b := by
  obtain ⟨p,q,t,r,hp,hq,pq,hxy,at'⟩ := h
  obtain ⟨u,g,_⟩ := (ac_total w y x).2
  have hyx := (l' _ _ _).mpr g
  have ru := repeat_mirror (K:=ac_compact Q e o) w (fun _ _ _ => Iff.rfl) l' (.inr ⟨hxy,hyx⟩)
  have tt : am_star Q e o t t := by
    obtain ⟨_,_,pp,_⟩ := hp
    obtain ⟨_,_,qq,_⟩ := hq
    exact ac_star_product w (ro_self w pp.1) (ro_self w qq.1) pq pq
  obtain ⟨v,bt,_⟩ := am_total w (am_star_axis w (am_star_rev w ab)) t
  have eq : v = u := pin (rw_exact pin (am_star_axis w (am_star_rev w ru)))
    (am_star_congr w (ac_star_product w ab tt at' bt) ru am_refl)
  exact ⟨q,p,t,u,hq,hp,aq_comm w pq (diagonal_live w hq).1,hyx,eq ▸ bt⟩

theorem locality_norm (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∃ a, Amplitude Q e o L x y a ∧ NormAt Q e o a r) ↔
    ∃ a b, Amplitude Q e o L x y a ∧ Amplitude Q e o L y x b ∧ am_mul Q e o a b r := by
  constructor
  · rintro ⟨a,h,b,ab,m⟩
    exact ⟨a,b,h,locality_reverse w pin l' h ab,m⟩
  rintro ⟨a,b,h,g,m⟩
  obtain ⟨t,_,at',_⟩ := am_star_total w (ad_axis w m)
  have u := locality_reverse w pin l' h at'
  have eq := amplitude_unique w pin
    (fun i j _ _ p q => ac_partner_unique w ((l' i j _).mp p) ((l' i j _).mp q)) u g
  exact ⟨a,h,b,eq ▸ at',m⟩

/-- A diagonal of G G* is a sum of squared norms of the normalized entries. -/
def StabilityDiagonal (Q : X → X → Prop) (e o : X) (L : X → X → X → Prop)
    (H : (ι → X → Prop) → X → Prop) (Y : ι → X) (i : ι) (t : X) :=
  H (fun j r => ∃ a, Amplitude Q e o L (Y i) (Y j) a ∧ NormAt Q e o a r) t

theorem locality_diagonal (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o false R) (move : ∀ i, ChartPart Q e o R (Y₁ i) (Z₁ i))
    (ball : ∀ i, rball Q e o (Y₁ i)) (sum : IndexSum Q o I H) (i : ι) (t : X) :
    StabilityDiagonal Q e o L H Y₁ i t ↔ StabilityDiagonal Q e o L H Z₁ i t := by
  have each (j : ι) (r : X) :
      (∃ a, Amplitude Q e o L (Y₁ i) (Y₁ j) a ∧ NormAt Q e o a r) ↔
        ∃ a, Amplitude Q e o L (Z₁ i) (Z₁ j) a ∧ NormAt Q e o a r := by
    have path : EdgeWord Q e o i i (SnocEdge Q e o (fun U => U i j) j i) := word_snoc word_edge
    exact (locality_norm w pin l').trans
      (((chart_kernel_word (x:=r) w pin k' l' path move).2 law ball).trans (locality_norm w pin l').symm)
  exact ⟨fun h => index_map sum h (fun j r _ => (each j r).mp),
    fun h => index_map sum h (fun j r _ => (each j r).mpr)⟩

#print axioms locality_reverse
#print axioms locality_norm
#print axioms StabilityDiagonal
#print axioms locality_diagonal
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
