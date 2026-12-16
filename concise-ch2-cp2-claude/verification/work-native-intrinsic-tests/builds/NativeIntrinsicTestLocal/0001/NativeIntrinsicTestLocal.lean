import NativeGraphDual

/-! Each diagonal fixes its row projection. A detected contact cannot carry a central label, which forces the same projection throughout. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

def LocalRead (Q : X → X → Prop) (e f o : X) (A : X → X → X → Prop) :=
  (∀ x y, ∃ z, A x y z) ∧
  (∀ x y z, A x y z → ∃ q t, RowMeasure Q e f o x y q t ∧
    ((A x x o ∧ z=q) ∨ (A x x e ∧ z=t))) ∧
  ∀ x a b, A x x a → A x x b → a=b

theorem local_values (h : FactorGeometry Q e f o) (g : LocalRead Q e f o A)
    (m : RowMeasure Q e f o x y q t) :
    (A x x o → ∀ z, A x y z ↔ z=q) ∧ (A x x e → ∀ z, A x y z ↔ z=t) := by
  obtain ⟨_,_,_,_,only⟩ := h.arithmetic.values x y
  obtain ⟨rfl,rfl⟩ := only _ _ m
  have branch {z} (v : A x y z) : (A x x o ∧ z=q) ∨ (A x x e ∧ z=t) := by
    obtain ⟨_,_,n,r⟩ := g.2.1 _ _ _ v
    obtain ⟨a,b⟩ := only _ _ n
    exact Or.imp (fun i => ⟨i.1,i.2.trans a⟩) (fun i => ⟨i.1,i.2.trans b⟩) r
  have conflict (u : A x x o) (v : A x x e) : False :=
    h.spine.unit (g.2.2 x _ _ u v ▸ h.spine.origin)
  have full {b} (u : ∀ z, A x y z → z=b) (z : X) : A x y z ↔ z=b := by
    obtain ⟨w,v⟩ := g.1 x y
    exact ⟨u z,fun d => ((u w v).trans d.symm) ▸ v⟩
  exact ⟨fun u => full fun _ v => ((branch v).resolve_right fun r => conflict u r.1).2,
    fun u => full fun _ v => ((branch v).resolve_left fun r => conflict r.1 u).2⟩

theorem local_constant (h : FactorGeometry (Detected A) e f o) (c : TableCentre A o)
    (g : LocalRead (Detected A) e f o A) (x : X) :
    (A o o o → A x x o) ∧ (A o o e → A x x e) := by
  have pin {z} (u : A o o z) (r : ∀ y, Detected A x y → ∀ w, A x y w ↔ w=z) : x=o := by
    apply h.spine.pin
    intro y hit
    have v := r y hit
    obtain ⟨_,_,t,b,s,w⟩ := hit
    exact t.2 ⟨o,o,c,b,s,((v _).mp w).symm ▸ u⟩
  obtain ⟨_,a⟩ := g.1 x x
  obtain ⟨_,_,_,b⟩ := g.2.1 _ _ _ a
  rcases b with b|b
  · exact ⟨fun _ => b.1,fun u =>
      (pin u fun _ hit => (local_values h g (endpoint_contact h hit)).1 b.1).symm ▸ u⟩
  exact ⟨fun u =>
    (pin u fun _ hit => (local_values h g (endpoint_contact h hit)).2 b.1).symm ▸ u,
    fun _ => b.1⟩

theorem graph_local (h : FactorGeometry Q e f o) (v : RowGraph Q e f o A) :
    LocalRead Q e f o A := by
  have d (x : X) := measurement_values (A:=A) h (endpoint_diagonal h x)
  rcases v with l|l
  · refine ⟨?_,?_,fun x a b u w => (((d x).1 l a).mp u).trans (((d x).1 l b).mp w).symm⟩
    · intro x y
      obtain ⟨_,_,m,_⟩ := h.arithmetic.values x y
      exact ⟨_,(l _ _ _).mpr ⟨_,m⟩⟩
    intro x y z a
    obtain ⟨_,m⟩ := (l x y z).mp a
    exact ⟨_,_,m,.inl ⟨((d x).1 l _).mpr rfl,rfl⟩⟩
  refine ⟨?_,?_,fun x a b u w => (((d x).2 l a).mp u).trans (((d x).2 l b).mp w).symm⟩
  · intro x y
    obtain ⟨_,_,m,_⟩ := h.arithmetic.values x y
    exact ⟨_,(l _ _ _).mpr ⟨_,m⟩⟩
  intro x y z a
  obtain ⟨_,m⟩ := (l x y z).mp a
  exact ⟨_,_,m,.inr ⟨((d x).2 l _).mpr rfl,rfl⟩⟩

theorem local_iff (h : FactorGeometry (Detected A) e f o) (c : TableCentre A o) :
    LocalRead (Detected A) e f o A ↔ RowGraph (Detected A) e f o A := by
  refine ⟨?_,graph_local h⟩
  intro g
  obtain ⟨_,v⟩ := g.1 o o
  obtain ⟨_,_,_,b⟩ := g.2.1 _ _ _ v
  rcases b with b|b
  · left
    intro x y z
    obtain ⟨_,_,m,_⟩ := h.arithmetic.values x y
    exact ((local_values h g m).1 ((local_constant h c g x).1 b.1) z).trans
      ((measurement_values h m).1 (fun _ _ _ => Iff.rfl) z).symm
  right
  intro x y z
  obtain ⟨_,_,m,_⟩ := h.arithmetic.values x y
  exact ((local_values h g m).2 ((local_constant h c g x).2 b.1) z).trans
    ((measurement_values h m).2 (fun _ _ _ => Iff.rfl) z).symm

#print axioms LocalRead
#print axioms local_values
#print axioms local_constant
#print axioms graph_local
#print axioms local_iff
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
