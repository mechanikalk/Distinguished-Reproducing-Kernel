import BYuFilter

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
variable {K L : X → X → X → Prop}
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

/-- The two multipliers for an enlarged mask are fixed before
    the layer, the first endpoint and the square bound. -/
def BYuMove (Q : X → X → Prop) (e o A B h g c d : X) : Prop :=
  ∀ i G, BORepeat Q e o (BUCoeff Q e o A B h) i G →
    ∃ H, BORepeat Q e o (BUCoeff Q e o A B g) i H ∧
      ∀ x N k y l, rc_count Q e o x → ¬ SameRow Q x o → rc_count Q e o k →
        am_mul Q e o c x y → am_mul Q e o d k l →
        BYuWindow Q e o G x N k → BYuWindow Q e o H y N l

theorem byu_agree (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (hg : rc_count Q e o g)
    (support : ∀ p, CountPrime Q e o p → (CountDvd Q e o p h ↔ CountDvd Q e o p g)) :
    BYuMove Q e o A B h g e e := by
  have src := bu_data w (bu_law w hA hB hh)
  have out := bu_data w (bu_law w hA hB hg)
  have agree : BOAgree Q e o (BUCoeff Q e o A B h) (BUCoeff Q e o A B g) := by
    refine be_finite_compare w hA hB hg support ?_
    intro p n r hp _ left right
    obtain ⟨_,_,_,unique⟩ := bu_count w hA hB hp
    exact am_trans (am_rev (unique p n am_refl left)) (unique p r am_refl right)
  intro i G path
  obtain ⟨hi,data⟩ := bo_layer w src path
  obtain ⟨H,step⟩ := bo_supply (F := BUCoeff Q e o A B g) hi
  have same := (bo_layers w src out path step am_refl).mpr agree
  have row := (bo_layer w out step).2
  refine ⟨H,step,?_⟩
  intro x N k y l _ _ _ ex ek old n v hn nn yn nN read
  obtain ⟨u,base⟩ := (bo_sum_data w (bo_sum_data w data)).1 n hn nn
  have uv := (bo_total_iff w data row).mpr same n u v hn nn base read
  have xy := am_congr w am_one_left ex am_refl am_refl
  have kl := am_congr w am_one_left ek am_refl am_refl
  obtain ⟨a,ha,ya⟩ := yn
  obtain ⟨r,s,t,eu,sq,ks,cap⟩ := old n u hn nn
    ⟨a,ha,(ag_rows w (am_rev xy) am_refl am_refl).mp ya⟩ nN base
  exact ⟨r,s,t,am_move w eu am_refl uv am_refl,sq,am_move w ks kl am_refl am_refl,cap⟩

theorem byu_compose (w : rw_marked Q e o f M D P)
    (hc : rc_count Q e o c) (nc : ¬ SameRow Q c o) (hd : rc_count Q e o d)
    (left : BYuMove Q e o A B h g c d) (right : BYuMove Q e o A B g t a b)
    (ac : am_mul Q e o a c r) (bd : am_mul Q e o b d s) :
    BYuMove Q e o A B h t r s := by
  intro i G path
  obtain ⟨H,step,one⟩ := left i G path
  obtain ⟨I,next,two⟩ := right i H step
  refine ⟨I,next,?_⟩
  intro x N k y l hx nx hk rx sk old
  obtain ⟨z,hz,cx⟩ := cd_mul w hc hx
  obtain ⟨j,hj,dk⟩ := cd_mul w hd hk
  exact two z N j y l hz (aq_live w cx nc nx) hj (bhc_assoc w ac cx rx)
    (bhc_assoc w bd dk sk) (one x N k z j hx nx hk cx dk old)

theorem byu_finite (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (hh : rc_count Q e o h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (th : am_mul Q e o t h g) :
    ∃ c d, rc_count Q e o c ∧ ¬ SameRow Q c o ∧ rc_count Q e o d ∧
      ¬ SameRow Q d o ∧ BYuMove Q e o A B h g c d := by
  have he := count_one w
  have ne := am_one_live w
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨u,two⟩ := plus e e
  obtain ⟨v,three⟩ := plus u e
  have hu := rc_succ he two
  have hv := rc_succ hu three
  have nv := roc_live w hu three
  refine row_count_descent w (fun x => ∀ y, ¬ SameRow Q x o → am_mul Q e o x h y →
    ∃ c d, rc_count Q e o c ∧ ¬ SameRow Q c o ∧ rc_count Q e o d ∧
      ¬ SameRow Q d o ∧ BYuMove Q e o A B h y c d) ?_ ht g nt th
  intro x hx ih y nx xy
  have hy := count_mul w hx hh xy
  rcases hs_row_cases w x e with xe|xe
  · have yh := am_congr w xy am_one_left xe am_refl
    exact ⟨e,e,he,ne,he,ne,byu_agree w hA hB hh hy (fun _ _ =>
      ⟨fun hit => cd_move w hit am_refl (am_rev yh),fun hit => cd_move w hit am_refl yh⟩)⟩
  obtain ⟨p,hp,b,hb,pb⟩ := count_prime_factor w hx nx xe
  have nb := fun bo => nx ((am_zero w pb).mpr (.inr bo))
  have bx := cd_drop w hb hp.1 nx (aq_comm w pb (cd_axis w hb)) hp.2.2.1
  obtain ⟨s,hs,bh⟩ := cd_mul w hb hh
  have ps := bhc_assoc w pb bh xy
  obtain ⟨c,d,hc,nc,hd,nd,prev⟩ := ih b hb bx s nb bh
  rcases cd_decide w hp.1 hs with hit|keep
  · refine ⟨c,d,hc,nc,hd,nd,byu_compose w hc nc hd prev
      (byu_agree w hA hB hs hy ?_) am_one_left am_one_left⟩
    intro q hq
    refine ⟨fun qs => cd_trans w qs ⟨p,hp.1,aq_comm w ps (cd_axis w hs)⟩,?_⟩
    intro qy
    exact (count_euclid w hq hp.1 hs ps qy).elim (fun qp => cd_trans w qp hit) (fun qs => qs)
  obtain ⟨r,hr,vp⟩ := cd_mul w hv hp.1
  have nr := aq_live w vp nv hp.2.1
  obtain ⟨l,hl,rr⟩ := cd_mul w hr hr
  obtain ⟨a,ha,lc⟩ := cd_mul w hl hc
  obtain ⟨f',hf,vd⟩ := cd_mul w hv hd
  refine ⟨a,f',ha,aq_live w lc (aq_live w rr nr nr) nc,hf,aq_live w vd nv nd,
    byu_compose w hc nc hd prev ?_ lc vd⟩
  intro j H path
  have data := bu_data w (bu_law w hA hB hs)
  have out := bu_data w (bu_law w hA hB hy)
  obtain ⟨z,fz⟩ := data.1 p hp.1 hp.2.1
  obtain ⟨box,rel⟩ := be_column w hA hB hs hp keep ps fz
  have hz := be_integer w box
  obtain ⟨I,step,link⟩ := be_walk w data out hp.1 hp.2.1 hz rel path
  refine ⟨I,step,?_⟩
  intro m N k α β hm nm hk lm vk old
  obtain ⟨γ,kk⟩ := plus k k
  have uk := (ri_double w two).mpr kk
  have sum := ad_right w (an_group w) three uk am_one_left vk
  exact byu_filter w (bo_layer w data path).2 (bo_layer w out step).2 hp.1 hp.2.1
    hz box link hk kk sum hm nm two three vp rr lm old

#print axioms BYuMove
#print axioms byu_agree
#print axioms byu_compose
#print axioms byu_finite
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
