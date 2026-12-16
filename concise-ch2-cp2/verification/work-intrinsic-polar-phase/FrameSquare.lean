import FrameBoost

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
open SectionGlue CycleForms PhaseGrowth
variable {F : Type} [Fld F] {a b x y i : F}

/-- At a phase the finite compact quarter-turn has only two nonzero
    entries in its active block. The other spatial direction stays fixed. -/
theorem frame_action (sq : i*i = -𝟙) (Z : P3 F) :
    fullCompact 𝟘 𝟙 (i,𝟘) Z = (i*Z.2.1,i*Z.1,Z.2.2) := by
  have sk := forced_skew sq
  dsimp only [fullCompact,h]
  rw [sk]
  apply Prod.ext
  · dsimp only
    fring
  apply Prod.ext
  · dsimp only
    calc
      _ = i*Z.1 + (𝟙 + i*i)*Z.2.1 := by fring
      _ = _ := by rw [sq,addN,zero_mul,add0]
  dsimp only
  fring

/-- The same motion commutes with all finite boosts on this axis
    and preserves the positive form everywhere. -/
theorem frame_commute (sq : i*i = -𝟙) :
    let G := fullCompact 𝟘 𝟙 (i,𝟘)
    G (𝟙,po)=(𝟘,i,𝟘) ∧ G (G (𝟙,po))=(-𝟙,po) ∧
    (∀ X Y, hh (G X) (G Y)=hh X Y) ∧
    (∀ X Y, kk (G X) (G Y)=kk X Y) ∧
    ∀ c d Z, H c d (G Z)=G (H c d Z) := by
  intro G
  have col : G (𝟙,po)=(𝟘,i,𝟘) := compact_first _ _ _
  have n : 𝟘*𝟘 + h (i,𝟘) (i,𝟘) = 𝟙 := by
    rw [h,forced_skew sq,mul_neg,sq,neg_neg,zero_mul,zero_mul,add0,zero_add]
  have keep := compact_orthogonal cj0 cj1 n (by rw [add0,mul1])
  refine ⟨col,?_,keep,fun _ _ => congrArg cu (keep _ _),?_⟩
  · rw [col]
    change fullCompact 𝟘 𝟙 (i,𝟘) (𝟘,i,𝟘) = (-𝟙,po)
    rw [frame_action sq]
    dsimp only [po]
    rw [sq,mul_zero]
  intro c d Z
  unfold G
  rw [frame_action sq,frame_action sq]
  apply Prod.ext
  · dsimp only [H]
    fring
  apply Prod.ext
  · dsimp only [H]
    fring
  exact rfl

/-- The three transported cubic comparisons are sufficient even if
    the proposed compact map is supplied just at the tested arguments. -/
theorem frame_square_read (fa : a†=a) (nb : b≠𝟘) (hyp : a*a + -(b*b) = 𝟙)
    (G : P3 F → P3 F) (orth : kk (G (𝟙,po)) (𝟙,po)=𝟘)
    (turn : G (G (𝟙,po))=(-𝟙,po))
    (square : H a b (G (𝟙,po)) = G (H a b (𝟙,po)))
    (unit : kk (G (𝟙,po)) (G (𝟙,po)) = kk (𝟙,po) (𝟙,po))
    (move : kk (G (H a b (𝟙,po))) (G (𝟙,po)) = kk (H a b (𝟙,po)) (𝟙,po))
    (swap : kk (G (H a b (𝟙,po))) (G (G (𝟙,po))) = kk (H a b (𝟙,po)) (G (𝟙,po))) :
    let P := G (𝟙,po)
    P.2.2=𝟘 ∧ P.2.1 * P.2.1†=𝟙 ∧
    Recurrent compactPoint negPoint po pe (sm (cu P.2.1) pe) := by
  rw [←square] at move swap
  rw [turn] at swap
  obtain ⟨_,z,n,_,_,cell⟩ := frame_read fa nb hyp _ orth unit move swap
  exact ⟨z,n,cell⟩

/-- At each live point both orientations are recovered. A returning
    image determines a globally commuting witness for the finite test. -/
theorem frame_cell_iff (fa : a†=a) (nb : b≠𝟘) (hyp : a*a + -(b*b) = 𝟙)
    (X Y : Pt F) :
    let E : P3 F := (𝟙,po)
    Recurrent compactPoint negPoint po X Y ↔
      X≠po ∧ ∃ P : P3 F, kk P E=𝟘 ∧ kk P P=kk E E ∧
      kk (H a b P) P=kk (H a b E) E ∧
      kk (H a b P) (-𝟙,po)=kk (H a b E) P ∧ Y=sm (cu P.2.1) X := by
  intro E
  constructor
  · intro cell
    obtain ⟨nx,j,sq,sk,e⟩ := recurrent_read.mp cell
    have opp := (opposite_branch sk sq).2.1
    let G := fullCompact 𝟘 𝟙 (-j,𝟘)
    obtain ⟨col,turn,_,keep,comm⟩ := frame_commute opp
    refine ⟨nx,G E,(frame_zero _).mpr (congrArg Prod.fst col),keep E E,?_,?_,?_⟩
    · rw [comm]
      exact keep _ _
    · rw [comm,←turn]
      exact keep _ _
    unfold E G
    rw [col]
    have cube : cu (-j) = j := by rw [cu,opp,mul_neg,neg_mul,one_mul,neg_neg]
    dsimp only
    rw [cube,e]
  rintro ⟨nx,P,orth,unit,move,swap,e⟩
  obtain ⟨_,_,_,sk,sq,_⟩ := frame_read fa nb hyp P orth unit move swap
  exact recurrent_read.mpr ⟨nx,_,sq,sk,e⟩

/-- A single finite square at the reference, with a compact cubic
    isometry, characterizes population of the simultaneous return. -/
theorem frame_square_iff (fa : a†=a) (nb : b≠𝟘) (hyp : a*a + -(b*b) = 𝟙) :
    let E : P3 F := (𝟙,po)
    (∃ X Y : Pt F, Recurrent compactPoint negPoint po X Y) ↔
    ∃ G : P3 F → P3 F, kk (G E) E=𝟘 ∧ G (G E)=(-𝟙,po) ∧
      H a b (G E) = G (H a b E) ∧ ∀ Z W, kk (G Z) (G W) = kk Z W := by
  intro E
  constructor
  · rintro ⟨_,_,cell⟩
    obtain ⟨_,j,sq,_,_⟩ := recurrent_read.mp cell
    obtain ⟨col,turn,_,keep,comm⟩ := frame_commute sq
    exact ⟨_,(frame_zero _).mpr (congrArg Prod.fst col),turn,comm a b E,keep⟩
  rintro ⟨G,orth,turn,square,keep⟩
  exact ⟨_,_,(frame_square_read fa nb hyp G orth turn square
    (keep _ _) (keep _ _) (keep _ _)).2.2⟩

/-- The fixed 3-4-5 boost supplies a test without a choice of coefficients.
    All signed boost identities are included in the equivalence. -/
theorem frame_example_iff (F : Type) [Fld F] :
    let E : P3 F := (𝟙,po)
    let B := H ((four + 𝟙) * Fld.inv (three : F)) (four * Fld.inv three)
    (∃ X Y : Pt F, Recurrent compactPoint negPoint po X Y) ↔
    (∀ Z W, hh (B Z) W = hh Z (B W)) ∧
    (∀ Z W, hhMinus (B Z) (B W) = hhMinus Z W) ∧
    (∀ Z W, kkMinus (B Z) (B W) = kkMinus Z W) ∧
    ∃ G : P3 F → P3 F, kk (G E) E=𝟘 ∧ G (G E)=(-𝟙,po) ∧
      B (G E) = G (B E) ∧ ∀ Z W, kk (G Z) (G W)=kk Z W := by
  intro E B
  obtain ⟨fa,fb,hyp,nb,minus,cubes⟩ := H_example F
  dsimp only [H] at nb
  rw [mul1,mul_zero,add0] at nb
  exact ⟨fun r => ⟨H_self fa fb,minus,cubes,(frame_square_iff fa nb hyp).mp r⟩,
    fun h => (frame_square_iff fa nb hyp).mpr h.2.2.2⟩

#print axioms frame_action
#print axioms frame_commute
#print axioms frame_square_read
#print axioms frame_cell_iff
#print axioms frame_square_iff
#print axioms frame_example_iff
end Concise.FieldModel.EventFrame
