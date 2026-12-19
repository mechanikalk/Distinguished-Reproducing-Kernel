import HNRead
import HNGap
import HNReverse

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f s t a b c d g h i j k m n p q r u v x y z : X}

variable {K L : X → X → X → Prop}

variable {α β : Type} {I : α → Prop} {J : β → Prop}
variable {F : (α → X → Prop) → X → Prop} {G : (β → X → Prop) → X → Prop}
variable {A : X → X → (α → X) → (α → X) → Prop}
variable {B : X → X → (β → X) → (β → X) → Prop}
variable {R : (α → X) → (α → X) → Prop} {φ ψ ρ σ : α → X}
variable {ι : α} {κ : β} {ξ η μ : X}
variable {C E : X → X → X → Prop}
variable {T S : X → X → (X → X → X → Prop) → Prop}
variable {W : X → X → X → (X → X → X → Prop) → Prop}


variable {U V Y Z N O B₀ B₁ C₀ C₁ : (X × (α → X)) × (X × (α → X))}
variable {ν : α}

variable {γ : Type} {Λ : γ → Prop} {δ : γ → γ}
variable {U₀ V₀ Y₀ Z₀ P₀ R₀ T₀ S₀ U₁ V₁ Y₁ Z₁ P₁ R₁ T₁ S₁ U₂ V₂ Y₂ Z₂ : γ → X → Prop}
variable {L₀ L₁ : (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → (γ → X → Prop) → Prop}
variable {𝒞 : (γ → X → Prop) → Prop}

variable {A₁ : X → X → (α → X) → (α → X) → Prop}
variable {B₁' : X → X → (β → X) → (β → X) → Prop}
variable {I₀ : ((X → X → X) × α × β) → Prop}
variable {F₀ : ((((X → X → X) × α × β) → X → Prop) → X → Prop)}
variable {Γ Ξ : α → γ → X → Prop}
variable {Γ₀ Ξ₀ : ((X → X → X) × α × β) → γ → X → Prop}

/-- Record the differences of the two trials at each place. The input
    on the next observation is read against the current reverse table. -/
def HNChart (Q : X → X → Prop) (e o : X) {α γ : Type} (I : α → Prop) (Λ : γ → Prop) (δ : γ → γ)
    (A C : X → X → (α → X) → (α → X) → Prop)
    (Γ Ξ : α → γ → X → Prop) (H Y J : γ → X → Prop) : Prop :=
  (∀ i, I i → HNHas Λ (Γ i) ∧ HNHas Λ (Ξ i)) ∧ HNHas Λ H ∧ HNHas Λ Y ∧ HNHas Λ J ∧
  ∀ l, Λ l → ∃ x y h k x' y' h' k' φ ρ χ ψ σ θ,
    A x y φ ρ ∧ C h k ρ χ ∧ A x' y' ψ σ ∧ C h' k' σ θ ∧
    (∀ i, I i →
      (∀ c, Γ i l c → HNGap Q e o (φ i) (ψ i) c) ∧
      (∀ c, Ξ i l c → HNGap Q e o (ρ i) (σ i) c) ∧
      (∀ c, Γ i (δ l) c → HNGap Q e o (χ i) (θ i) c)) ∧
    (∀ c, H l c → HNGap Q e o h h' c) ∧
    (∀ c, Y l c → HNGap Q e o y y' c) ∧
    (∀ c, J l c → HNGap Q e o k k' c)

theorem hn_gap_move (w : rw_marked Q e o f M D P)
    (gap : HNGap Q e o x y c) (xu : SameRow Q x u) (yv : SameRow Q y v) :
    HNGap Q e o u v c := by
  obtain ⟨a,b,xa,yb,bc⟩ := gap
  exact ⟨a,b,ap_compat w xa xu am_refl am_refl,ap_compat w yb yv am_refl am_refl,bc⟩

variable {G₁ G₂ : X → γ → X → Prop}

/-- At a cell the two differences obey the two edge updates. -/
theorem hn_chart_cell (w : rw_marked Q e o f M D P)
    (chart : HNChart Q e o (fun j => False ∨ j = e) Λ δ (HKCell Q e o p) (HNCell Q e o p)
      G₁ G₂ V₀ Y₀ Z₀) :
    HNMove Q e o Λ δ p (G₁ e) V₀ Y₀ Z₀ := by
  obtain ⟨tables,hh,yy,jj,trial⟩ := chart
  refine ⟨(tables e (.inr rfl)).1,hh,yy,jj,?_⟩
  intro l hl u h y j x gu vh yv zj gx
  obtain ⟨a,b,c,d,a',b',c',d',φ,ρ,χ,ψ,σ,θ,
    ⟨pa,r,s,pr,ra,sum⟩,⟨⟨t,pt,add⟩,kd⟩,
    ⟨qa,r',s',pr',ra',sum'⟩,⟨⟨t',pt',add'⟩,kd'⟩,
    pos,head,last,last'⟩ := trial l hl
  obtain ⟨low,_,high⟩ := pos e (.inr rfl)
  have flux := hn_gap_move w (last' j zj) (am_rev kd) (am_rev kd')
  obtain ⟨m,pj,mx⟩ := hn_gap_sum w pt pt' add add' flux (high x gx) (head h vh)
  have ra'' := am_move w ra' (am_star_congr w pr' pr am_refl) am_refl am_refl
  obtain ⟨v,ru,vj⟩ := hn_gap_sum w ra ra'' sum sum' (hn_gap_move w (low u gu) pa qa) flux (last y yv)
  exact ⟨r,m,v,pr,pj,mx,ru,vj⟩

/-- Split the actual trials. The last discrepancy on the left supplies
    the incoming boundary term on the right. -/
theorem hn_chart_split (w : rw_marked Q e o f M D P)
    (cover : HKCover I J ι κ I₀) (head : HKHead Q κ B) (hκ : J κ)
    (ports : HNPorts Q e o I ι A₁)
    (chart : HNChart Q e o I₀ Λ δ (HKJoin ι κ A B) (HKJoin ι κ A₁ B₁')
      Γ₀ Ξ₀ V₀ Y₀ Z₀) :
    ∃ G, HNChart Q e o I Λ δ A A₁ (fun i => Γ₀ (HKLeft κ i)) (fun i => Ξ₀ (HKLeft κ i))
      V₀ (Γ₀ (HKRight ι κ)) G ∧
      HNChart Q e o J Λ δ B B₁' (fun j => Γ₀ (HKRight ι j)) (fun j => Ξ₀ (HKRight ι j))
        G Y₀ Z₀ := by
  obtain ⟨table,hh,yy,jj,trial⟩ := chart
  obtain ⟨_,j,_,hj,last⟩ := ports
  have left : ∀ i, I i → I₀ (HKLeft κ i) := fun i hi => (cover _).mpr (.inl ⟨i,hi,rfl⟩)
  have right : ∀ i, J i → I₀ (HKRight ι i) := fun i hi => (cover _).mpr (.inr ⟨i,hi,rfl⟩)
  refine ⟨Ξ₀ (HKLeft κ j),⟨fun i hi => table _ (left i hi),hh,(table _ (right κ hκ)).1,
    (table _ (left j hj)).2,?_⟩,⟨fun i hi => table _ (right i hi),
    (table _ (left j hj)).2,yy,jj,?_⟩⟩
  · intro l hl
    obtain ⟨x,y,h,k,x',y',h',k',φ,ρ,χ,ψ,σ,θ,⟨m,a,b⟩,⟨n,c,_⟩,
      ⟨m',a',b'⟩,⟨n',c',_⟩,pos,first,_⟩ := trial l hl
    refine ⟨x,m,h,n,x',m',h',n',_,_,_,_,_,_,a,c,a',c',fun i hi => pos _ (left i hi),first,?_,?_⟩
    · exact fun t st => hn_gap_move w ((pos _ (right κ hκ)).1 t st)
        (head _ _ _ _ b).1 (head _ _ _ _ b').1
    exact fun t st => hn_gap_move w ((pos _ (left j hj)).2.1 t st)
      (last _ _ _ _ c).2 (last _ _ _ _ c').2
  intro l hl
  obtain ⟨x,y,h,k,x',y',h',k',φ,ρ,χ,ψ,σ,θ,⟨m,_,b⟩,⟨n,c,d⟩,
    ⟨m',_,b'⟩,⟨n',c',d'⟩,pos,_,low,high⟩ := trial l hl
  refine ⟨m,y,n,k,m',y',n',k',_,_,_,_,_,_,b,d,b',d',fun i hi => pos _ (right i hi),?_,low,high⟩
  exact fun t st => hn_gap_move w ((pos _ (left j hj)).2.1 t st)
    (last _ _ _ _ c).2 (last _ _ _ _ c').2

#print axioms HNChart
#print axioms hn_gap_move
#print axioms hn_chart_cell
#print axioms hn_chart_split
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
