import RHStabilityResidual
import RHPacketPositive
import RHShellCube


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

/-- Positivity of the normalized cubic returned by selection. -/
theorem locality_positive (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (sum : IndexSum Q o I H) (Y : ι → X) :
    PacketPositive Q e o I H (fun i j => Amplitude Q e o K (Y i) (Y j)) := by
  have law := packet_compact (Y:=fun i => (e,Y i)) w pin sum (fun _ _ => am_unit)
  have pos := (law.2 (fun _ _ z => am_one_live w z.1)).2
  refine packet_map sum pos ?_
  rintro i j z _ _ ⟨u,h,c⟩
  have amp : Amplitude Q e o (fun i j => hs_pair Q e o true e i e j) (Y i) (Y j) u := h
  have lift (x y a b : X) (g : hs_pair Q e o true e x e y a) (sq : hs_cube Q e o a b) :
      K x y b := (k' x y b).mpr ((hs_compact w).mpr ⟨a,g,sq⟩)
  obtain ⟨_,_,_,_,_,_,_,_,m⟩ := h
  obtain ⟨t,n⟩ := scalar_norm w (ad_axis w m)
  obtain ⟨v,_,out,d,_⟩ := cube_amplitude w lift amp n
  obtain ⟨_,p,q⟩ := c
  obtain ⟨_,r,s⟩ := d
  have eq : v = z := pin (rw_exact pin (am_closed w q (am_closed w p (ad_axis w p))))
    (am_congr w s q am_refl (am_congr w r p am_refl am_refl))
  exact eq ▸ out

/-- Product of normalized entries with the three successive labels.
    Zero edges remain visible, so comparisons may specify their own domains. -/
def StabilityTriple (Q : X → X → Prop) (e o : X) (K : X → X → X → Prop)
    (Y : ι → X) (i j k : ι) :=
  SnocEdge Q e o (SnocEdge Q e o (fun U => U i j) j k) k i
    (fun p q => Amplitude Q e o K (Y p) (Y q))

theorem locality_triple (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (l' : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : hs_preserves Q e o true R) (other : hs_preserves Q e o false S)
    (move : ∀ i, ChartPart Q e o R (Y₁ i) (Z₁ i))
    (change : ∀ i, ChartPart Q e o S (Y₂ i) (Z₂ i))
    (ball : ∀ i, rball Q e o (Y₂ i)) (i j k : ι) (x : X) :
    (StabilityTriple Q e o K Y₁ i j k x ↔ StabilityTriple Q e o K Z₁ i j k x) ∧
    (StabilityTriple Q e o L Y₂ i j k x ↔ StabilityTriple Q e o L Z₂ i j k x) := by
  have path : EdgeWord Q e o i i (SnocEdge Q e o (SnocEdge Q e o (fun U => U i j) j k) k i) :=
    word_snoc (word_snoc word_edge)
  exact ⟨(chart_kernel_word w pin k' l' path move).1 law,
    (chart_kernel_word w pin k' l' path change).2 other ball⟩

/-- The two tests can be specialized to equality on the desired domains,
    or to equality of phase classes. They are fixed across both presentations. -/
def StabilityLocal (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop)
    (I : ι → Prop) (Y Z : ι → X) (phase cross : X → X → Prop) :=
  (∀ i j k, I i → I j → I k → ∀ a b,
    StabilityTriple Q e o K Y i j k a → StabilityTriple Q e o L Z i j k b → phase a b) ∧
  ∀ i j k l, I i → I j → I k → I l → ∀ a b,
    GramCross Q e o true (e,Y i) (e,Y j) (e,Y k) (e,Y l) a →
    GramCross Q e o false (e,Z i) (e,Z j) (e,Z k) (e,Z l) b → cross a b

theorem locality_restrict (sub : ∀ i, J i → I i) (phase cross : X → X → Prop)
    (localTest : StabilityLocal Q e o K L I Y₁ Y₂ phase cross) :
    StabilityLocal Q e o K L J Y₁ Y₂ phase cross :=
  ⟨fun i j k a b c => localTest.1 i j k (sub i a) (sub j b) (sub k c),
    fun i j k l a b c d => localTest.2 i j k l (sub i a) (sub j b) (sub k c) (sub l d)⟩

#print axioms locality_positive
#print axioms StabilityTriple
#print axioms locality_triple
#print axioms StabilityLocal
#print axioms locality_restrict
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
