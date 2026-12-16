import ReturnContactLabSpace

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 2000000
namespace Concise.TransverseLab.Three

variable {F : Type} [Skew F]

/-- A two-coordinate unitary rotation sends the second coordinate
of any input to zero, including when the first coordinate vanishes. -/
theorem rotate2 (x : TransverseLab.Pt F) :
    ∃ g : TransverseLab.Pt F → TransverseLab.Pt F, (∀ y, ∃ z, g z=y) ∧
      (∀ y z, TransverseLab.h (g y) (g z)=TransverseLab.h y z) ∧
      g TransverseLab.po = TransverseLab.po ∧ (g x).2=𝟬 := by
  rcases Skew.dec x.1 𝟬 with z|nz
  · exact ⟨TransverseLab.flip,fun y => ⟨TransverseLab.flip y,rfl⟩,TransverseLab.h_flip,rfl,z⟩
  obtain ⟨b,hb⟩ := solve nz (-x.2)
  obtain ⟨q,hs,hc,hn⟩ := Skew.normalize b
  change q*q*(𝟭+b*b⁎)=𝟭 at hn
  refine ⟨spin b q,?_,?_,?_,?_⟩
  · intro y
    have h2 : q*q*(𝟭+(-b)*(-b)⁎)=𝟭 := by
      rw [cjN,neg_mul,mul_neg,neg_neg,hn]
    have undo := spin_undo hc h2 y
    rw [neg_neg] at undo
    exact ⟨_,undo⟩
  · intro y z
    rw [spin_adjoint hs hc,spin_undo hc hn]
  · change (q*(𝟬 + -(𝟬*b⁎)),q*(𝟬*b+𝟬)) = (𝟬,𝟬)
    rw [zero_mul,zero_mul,neg_zero,add0,mul_zero]
  change q*(x.1*b+x.2)=𝟬
  rw [hb,neg_add,mul_zero]

def tailMap (g : TransverseLab.Pt F → TransverseLab.Pt F) (x : Pt F) : Pt F :=
  (x.1,g x.2)

def headMap (g : TransverseLab.Pt F → TransverseLab.Pt F) (x : Pt F) : Pt F :=
  ((g (head x)).1,(g (head x)).2,x.2.2)

theorem tail_turn (x : Pt F) :
    ∃ g : Pt F → Pt F, (∀ y, ∃ z, g z=y) ∧ (∀ y z, h (g y) (g z)=h y z) ∧
      (∀ a : F, g (a,𝟬,𝟬)=(a,𝟬,𝟬)) ∧ (g x).2.2=𝟬 := by
  obtain ⟨g,onto,pres,z,k⟩ := rotate2 x.2
  refine ⟨tailMap g,?_,?_,fun _ => pair_eq rfl z,k⟩
  · intro y
    obtain ⟨v,p⟩ := onto y.2
    exact ⟨(y.1,v),pair_eq rfl p⟩
  intro y w
  exact congrArg (fun u => y.1*w.1⁎ + u) (pres y.2 w.2)

theorem head_turn (x : Pt F) :
    ∃ g : Pt F → Pt F, (∀ y, ∃ z, g z=y) ∧ (∀ y z, h (g y) (g z)=h y z) ∧
      (g x).2.1=𝟬 ∧ (g x).2.2=x.2.2 := by
  obtain ⟨g,onto,pres,_,k⟩ := rotate2 (head x)
  refine ⟨headMap g,?_,?_,k,rfl⟩
  · intro y
    obtain ⟨v,p⟩ := onto (head y)
    exact ⟨(v.1,v.2,y.2.2),pair_eq (congrArg Prod.fst p) (pair_eq (congrArg Prod.snd p) rfl)⟩
  intro y w
  rw [h_head,h_head]
  exact congrArg (fun u => u+y.2.2*w.2.2⁎) (pres (head y) (head w))

theorem turn (x : Pt F) :
    ∃ g : Pt F → Pt F, (∀ y, ∃ z, g z=y) ∧ (∀ y z, h (g y) (g z)=h y z) ∧
      ∃ a : F, g x=(a,𝟬,𝟬) := by
  obtain ⟨g,onto,pres,_,t⟩ := tail_turn x
  obtain ⟨k,onto',pres',s,h⟩ := head_turn (g x)
  refine ⟨fun y => k (g y),?_,fun y z => (pres' _ _).trans (pres _ _),
    _,pair_eq rfl (pair_eq s (h.trans t))⟩
  intro y
  obtain ⟨a,rfl⟩ := onto' y
  obtain ⟨b,rfl⟩ := onto a
  exact ⟨b,rfl⟩

/-- The dimension-three obstruction is uniform over the two chosen
directions, even if one or both are zero. -/
theorem third (x y : Pt F) :
    ∃ z : Pt F, h x z=𝟬 ∧ h y z=𝟬 ∧ ∃ w, Q z w := by
  obtain ⟨g,onto,pres,a,ax⟩ := turn x
  obtain ⟨k,onto',pres',stay,t⟩ := tail_turn (g y)
  obtain ⟨v,vg⟩ := onto' pg
  obtain ⟨z,zv⟩ := onto v
  obtain ⟨u,ug⟩ := onto' (sm (-𝟭) pg)
  obtain ⟨w,wu⟩ := onto u
  have val (b : Pt F) : h b z=(k (g b)).2.2 := by
    rw [← pres b z,← pres' (g b) (g z),zv,vg,h_g]
  refine ⟨z,by rw [val x,ax,stay],(val _).trans t,w,?_⟩
  apply sym
  change h w z= -𝟭
  rw [val,wu,ug]
  exact mul1 _

theorem paired {a : F} (ha : a ≠ 𝟬) (x y : Pt F) :
    Q x y ↔ Q (sm a x) (sm (Skew.inv a)⁎ y) := by
  change h x y = -𝟭 ↔ h (sm a x) (sm (Skew.inv a)⁎ y) = -𝟭
  rw [h_left,h_right,cjJ]
  constructor
  · intro hx
    rw [hx,neg_mul,one_mul,mul_neg,mulI ha]
  intro hx
  have e : a*(h x y * Skew.inv a) = a*((-𝟭) * Skew.inv a) := by
    rw [hx,neg_mul,one_mul,mul_neg,mulI ha]
  exact cancel_right (inv_live ha) (mul_cancel ha e)


theorem kept {x : Pt F} (inc : ∀ y, Q pe y → Q x y) : x=pe := by
  have he : h (pe : Pt F) pe ≠ 𝟬 := by rw [h_e]; exact Skew.one_ne_zero
  have f := same_half (fun w _ => inc w) he
  rw [h_e,h_e] at f
  change (𝟭 : F)=x.1 at f
  have k : Q (pe : Pt F) (-𝟭,𝟭,𝟬) := sym _ _ ((h_e _).trans rfl)
  have j : Q (pe : Pt F) (-𝟭,𝟬,𝟭) := sym _ _ ((h_e _).trans rfl)
  have l : x.1*(-𝟭)⁎ + (x.2.1*𝟭⁎ + x.2.2*𝟬⁎) = -𝟭 := inc _ k
  have m : x.1*(-𝟭)⁎ + (x.2.1*𝟬⁎ + x.2.2*𝟭⁎) = -𝟭 := inc _ j
  rw [← f,one_mul,cjN,cj1,cj0,mul1,mul_zero,add0] at l
  rw [← f,one_mul,cjN,cj1,cj0,mul1,mul_zero,zero_add] at m
  exact pair_eq f.symm (pair_eq (add_cancel (l.trans (add0 _).symm))
    (add_cancel (m.trans (add0 _).symm)))

#print axioms rotate2
#print axioms tailMap
#print axioms headMap
#print axioms tail_turn
#print axioms head_turn
#print axioms turn
#print axioms third
#print axioms paired
#print axioms kept
end Concise.TransverseLab.Three

