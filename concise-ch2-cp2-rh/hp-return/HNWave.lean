import HNRead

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

/-- A reading whose successor is its multiple by the negative of z. -/
def HNWave (Q : X → X → Prop) (e o : X) {γ : Type} (Λ : γ → Prop) (δ : γ → γ) (z : X)
    (B : γ → X → Prop) : Prop :=
  HNHas Λ B ∧ ∀ l, Λ l → ∀ c d, B l c → B (δ l) d →
    ∃ t, am_mul Q e o z c t ∧ IntrinsicSum Q t d o

/-- After multiplication by the endpoint, the two readings follow
    the second column times the initial reading. -/
def HNColumn (Q : X → X → Prop) (e o : X) {γ : Type} (Λ : γ → Prop)
    (B U H : γ → X → Prop) (q v g : X) : Prop :=
  HNHas Λ U ∧ HNHas Λ H ∧
    ∀ l, Λ l → ∀ c u h, B l c → U l u → H l h →
      (∃ a, am_mul Q e o q u a ∧ am_mul Q e o v c a) ∧
      ∃ b, am_mul Q e o q h b ∧ am_mul Q e o g c b

variable {l l' p' q' u' v' g' t' a' b' c' x' y' z' : X}

/-- Clear only the accumulated cover product. In particular there
    is no division by a displacement, wave value or column entry. -/
theorem hn_weighted_move (w : rw_marked Q e o f M D P)
    (rq : Aligned Q e q) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (pq : am_mul Q e o p q q') (pn : NormAt Q e o p n)
    (norm : NormStep Q e o z n v g v' g')
    (pr : am_star Q e o p r) (pj : am_mul Q e o p j t) (tx : IntrinsicSum Q t x h)
    (ru : am_mul Q e o r u s) (sj : IntrinsicSum Q s j y)
    (zc : am_mul Q e o z c z') (zd : IntrinsicSum Q z' d o)
    (qu : am_mul Q e o q u a) (vc : am_mul Q e o v c a)
    (qh : am_mul Q e o q h b) (gc : am_mul Q e o g c b)
    (qx : am_mul Q e o q x a') (vd : am_mul Q e o v d a') :
    (∃ l, am_mul Q e o q' y l ∧ am_mul Q e o v' c l) ∧
    ∃ k, am_mul Q e o q' j k ∧ am_mul Q e o g' c k := by
  obtain ⟨p',pp',pn'⟩ := pn
  have axes := norm_step_axes w rv rg norm
  obtain ⟨x',y',zv,plus,nv,add⟩ := norm
  have rp := ad_axis w pq
  have rb := am_closed w pq rq
  have grp := an_group w
  obtain ⟨l,vz,_⟩ := am_total w rv z'
  have lc := am_compose w (aq_comm w zv rv) zc vz
  have la := ag_distrib w zd vz vd (am_zero_right w rv)
  obtain ⟨m,qt,_⟩ := am_total w rq t
  obtain ⟨k,gc',_⟩ := am_total w axes.2 c
  have mk := (rc_add_zero w am_refl).mp (az_rotate w (ag_distrib w tx qt qx qh)
    (an_swap w la) (ad_right w grp plus gc lc gc'))
  have nj := am_move w (am_compose w (aq_comm w pq rq) pj qt) am_refl am_refl mk
  have pm := am_move w pn' am_refl (am_star_congr w pp' pr am_refl) am_refl
  obtain ⟨i,ps,_⟩ := am_total w rp s
  obtain ⟨b',qi,_⟩ := am_total w rq i
  obtain ⟨c',by',_⟩ := am_total w rb y
  have na := packet_commute w qu (am_compose w pm ru ps) qi
  have sy := ag_distrib w sj (am_compose w (aq_comm w pq rq) ps qi) nj by'
  have yc := am_compose w nv vc na
  obtain ⟨l',vc',_⟩ := am_total w axes.1 c
  have eq := grp.single (ad_right w grp add yc gc' vc') sy
  exact ⟨⟨_,by',am_move w vc' am_refl am_refl eq⟩,_,nj,gc'⟩

theorem hn_wave_step (w : rw_marked Q e o f M D P)
    (step : ∀ j, Λ j → Λ (δ j))
    (rq : Aligned Q e q) (rv : Aligned Q e v) (rg : Aligned Q e g)
    (pq : am_mul Q e o p q q') (pn : NormAt Q e o p n)
    (norm : NormStep Q e o z n v g v' g')
    (wave : HNWave Q e o Λ δ z P₀)
    (col : HNColumn Q e o Λ P₀ U₀ V₀ q v g)
    (move : HNMove Q e o Λ δ p U₀ V₀ Y₀ Z₀) :
    HNColumn Q e o Λ P₀ Y₀ Z₀ q' v' g' := by
  refine ⟨move.2.2.1,move.2.2.2.1,?_⟩
  intro l hl c y j pc yy zz
  have next := step l hl
  obtain ⟨d,pd⟩ := wave.1 _ next
  obtain ⟨u,uu⟩ := col.1 l hl
  obtain ⟨h,vh⟩ := col.2.1 l hl
  obtain ⟨x,ux⟩ := col.1 _ next
  obtain ⟨h',vh'⟩ := col.2.1 _ next
  obtain ⟨⟨a,qu,vc⟩,b,qh,gc⟩ := col.2.2 l hl c u h pc uu vh
  obtain ⟨a',qx,vd⟩ := (col.2.2 _ next d x h' pd ux vh').1
  obtain ⟨z',zc,zd⟩ := wave.2 l hl c d pc pd
  obtain ⟨r,t,s,pr,pj,tx,ru,sj⟩ := move.2.2.2.2 l hl u h y j x uu vh yy zz ux
  exact hn_weighted_move w rq rv rg pq pn norm pr pj tx ru sj zc zd qu vc qh gc qx vd

#print axioms HNWave
#print axioms HNColumn
#print axioms hn_weighted_move
#print axioms hn_wave_step
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
