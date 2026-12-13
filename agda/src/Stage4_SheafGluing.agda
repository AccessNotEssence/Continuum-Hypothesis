{-# OPTIONS --without-K --safe #-}

--------------------------------------------------------------------------------
-- Stage4_SheafGluing.agda: Stage 4 (S_Gluing) — Arbitrary Indexed Covers & Sheaf Gluing
-- Historical Lineage: Jean Leray (1945), Cartan & Serre (1955), A. Grothendieck (SGA 4),
--                     Saunders Mac Lane & Ieke Moerdijk (1992)
--
-- Part A (General Indexed Sheaf Theory over Poset Sites):
--   Formalizes Poset Sites, contravariant Presheaves, and Arbitrary I-Indexed Open
--   Covers {U_i}_{i ∈ I} (for any index set I : Set, finite or infinite!), proving
--   general gluing uniqueness across arbitrary indexed covers.
-- Part B (Universal Function-Space Sheaf over Arbitrary Space X & Index Set I):
--   Constructively proves both Locality and Gluing Existence for observable fields
--   over ANY base space X, ANY value type A, and ANY I-indexed open cover of W ⊆ X
--   without postulating funext or K (--without-K --safe).
-- Part C (Concrete Strict-Equality Instantiation):
--   Instantiates a strict-≡ binary sheaf over TwoChartSite.
--------------------------------------------------------------------------------

module Stage4_SheafGluing where

open import Core

-- ============================================================================
-- Part A: General Poset Sites, Presheaves & Arbitrary I-Indexed Open Covers
-- ============================================================================

record Site : Set₁ where
  field
    Open    : Set
    _≤_     : Open → Open → Set
    ≤-refl  : ∀ {U} → U ≤ U
    ≤-trans : ∀ {U V W} → U ≤ V → V ≤ W → U ≤ W

record Presheaf (S : Site) : Set₁ where
  open Site S
  field
    Section  : Open → Set
    res      : ∀ {U V} → U ≤ V → Section V → Section U
    res-id   : ∀ {U} (s : Section U) → res ≤-refl s ≡ s
    res-comp : ∀ {U V W} (p : U ≤ V) (q : V ≤ W) (s : Section W)
             → res p (res q s) ≡ res (≤-trans p q) s

-- Arbitrary I-Indexed Open Cover: W = ⋃_{i ∈ I} U_i with pairwise overlaps Inter i j
record IndexedCover (S : Site) (I : Set) : Set where
  open Site S
  field
    W      : Open
    U      : I → Open
    Inter  : I → I → Open
    u≤w    : (i : I) → U i ≤ W
    i≤left : (i j : I) → Inter i j ≤ U i
    i≤right : (i j : I) → Inter i j ≤ U j

-- Compatible family of local sections {s_i ∈ F(U_i)}_{i ∈ I} agreeing on all overlaps
record IndexedCompatibleFamily {S : Site} {I : Set}
                               (F : Presheaf S) (C : IndexedCover S I) : Set where
  open Presheaf F
  open IndexedCover C
  field
    sec       : (i : I) → Section (U i)
    coherence : (i j : I) → res (i≤left i j) (sec i) ≡ res (i≤right i j) (sec j)

-- Global section g ∈ F(W) gluing an entire I-indexed compatible family
record IsIndexedGlued {S : Site} {I : Set} (F : Presheaf S) (C : IndexedCover S I)
                      (fam : IndexedCompatibleFamily F C)
                      (g : Presheaf.Section F (IndexedCover.W C)) : Set where
  open Presheaf F
  open IndexedCover C
  open IndexedCompatibleFamily fam
  field
    proj : (i : I) → res (u≤w i) g ≡ sec i

-- Sheaf Axiom for an Arbitrary I-Indexed Cover {U_i}_{i ∈ I}
record IsIndexedSheaf {S : Site} {I : Set} (F : Presheaf S) (C : IndexedCover S I) : Set where
  open Presheaf F
  open IndexedCover C
  field
    locality : (g₁ g₂ : Section W)
             → ((i : I) → res (u≤w i) g₁ ≡ res (u≤w i) g₂)
             → g₁ ≡ g₂
    glue     : (fam : IndexedCompatibleFamily F C)
             → Σ (Section W) (IsIndexedGlued F C fam)

-- [Theorem 4.G1]: Universal Uniqueness of Sheaf Gluing over Arbitrary Index Set I
indexed-gluing-uniqueness : ∀ {S : Site} {I : Set} {F : Presheaf S} {C : IndexedCover S I}
                          → IsIndexedSheaf F C
                          → (fam : IndexedCompatibleFamily F C)
                          → (g₁ g₂ : Presheaf.Section F (IndexedCover.W C))
                          → IsIndexedGlued F C fam g₁
                          → IsIndexedGlued F C fam g₂
                          → g₁ ≡ g₂
indexed-gluing-uniqueness sh fam g₁ g₂ gl₁ gl₂ =
  IsIndexedSheaf.locality sh g₁ g₂
    (λ i → trans (IsIndexedGlued.proj gl₁ i) (sym (IsIndexedGlued.proj gl₂ i)))

-- ============================================================================
-- Part B: Universal Function-Space Sheaf over Arbitrary Space X & Cover {U_i}_{i ∈ I}
-- ============================================================================

-- On any base space X : Set, an open predicate is P : X → Set, and a local section
-- of A-valued observables over P is a dependent field (x : X) → P x → A.
FieldOn : (X A : Set) → (X → Set) → Set
FieldOn X A P = (x : X) → P x → A

-- Pointwise equality of observable fields (Setoid equality avoiding funext postulates)
_≈ᶠ_ : ∀ {X A : Set} {P : X → Set} → FieldOn X A P → FieldOn X A P → Set
f ≈ᶠ g = ∀ x px → f x px ≡ g x px

-- Constructive Open Cover Witness for W = ⋃_{i ∈ I} U_i on an arbitrary space X:
-- Each point x ∈ W is covered by some chart U_i with coherent inclusion witness.
record PredicateCover (X I : Set) : Set₁ where
  field
    W     : X → Set
    U     : I → (X → Set)
    inc   : (i : I) (x : X) → U i x → W x
    cover : (x : X) (wx : W x) → Σ I (λ i → Σ (U i x) (λ uix → inc i x uix ≡ wx))

-- Restriction of a global field on W to chart U_i
resField : ∀ {X A I : Set} (C : PredicateCover X I) (i : I)
         → FieldOn X A (PredicateCover.W C) → FieldOn X A (PredicateCover.U C i)
resField C i g x uix = g x (PredicateCover.inc C i x uix)

-- Arbitrary I-indexed family of local fields compatible on every overlap x ∈ U_i ∩ U_j
record CompatibleFieldFamily {X I : Set} (A : Set) (C : PredicateCover X I) : Set where
  open PredicateCover C
  field
    localField : (i : I) → FieldOn X A (U i)
    overlapEq  : (i j : I) (x : X) (uix : U i x) (ujx : U j x)
               → localField i x uix ≡ localField j x ujx

-- [Theorem 4.G2]: General Indexed Gluing Operator (S_Gluing_Indexed)
-- Constructively glues ANY I-indexed compatible family over ANY space X into a global field!
S_Gluing_Indexed : ∀ {X A I : Set} (C : PredicateCover X I)
                 → CompatibleFieldFamily A C
                 → FieldOn X A (PredicateCover.W C)
S_Gluing_Indexed C fam x wx =
  let (i , (uix , _)) = PredicateCover.cover C x wx
  in CompatibleFieldFamily.localField fam i x uix

-- [Theorem 4.G3]: Gluing Restriction Theorem over Arbitrary Index Set I
-- Restricting the glued global field back to ANY chart U_j recovers localField j pointwise.
S_Gluing_Indexed_restricts : ∀ {X A I : Set} (C : PredicateCover X I)
                           → (fam : CompatibleFieldFamily A C)
                           → (j : I)
                           → resField C j (S_Gluing_Indexed C fam)
                             ≈ᶠ CompatibleFieldFamily.localField fam j
S_Gluing_Indexed_restricts C fam j x ujx =
  let (i , (uix , _)) = PredicateCover.cover C x (PredicateCover.inc C j x ujx)
  in CompatibleFieldFamily.overlapEq fam i j x uix ujx

-- [Theorem 4.G4]: Locality / Pointwise Uniqueness over Arbitrary Index Set I
-- Any two global fields agreeing on every chart U_i are pointwise identical across W.
S_Gluing_Indexed_unique : ∀ {X A I : Set} (C : PredicateCover X I)
                        → (g₁ g₂ : FieldOn X A (PredicateCover.W C))
                        → ((i : I) → resField C i g₁ ≈ᶠ resField C i g₂)
                        → g₁ ≈ᶠ g₂
S_Gluing_Indexed_unique C g₁ g₂ agree x wx with PredicateCover.cover C x wx
... | (i , (uix , refl)) = agree i x uix

-- ============================================================================
-- Part C: Concrete Strict-≡ Instantiation on TwoChartSite (Special Case I = Bool)
-- ============================================================================

data Region : Set where
  regI : Region
  regU : Region
  regV : Region
  regW : Region

data _⊑_ : Region → Region → Set where
  ⊑-refl : ∀ {R} → R ⊑ R
  i⊑u    : regI ⊑ regU
  i⊑v    : regI ⊑ regV
  i⊑w    : regI ⊑ regW
  u⊑w    : regU ⊑ regW
  v⊑w    : regV ⊑ regW

⊑-trans : ∀ {A B C} → A ⊑ B → B ⊑ C → A ⊑ C
⊑-trans ⊑-refl q = q
⊑-trans p ⊑-refl = p
⊑-trans i⊑u u⊑w  = i⊑w
⊑-trans i⊑v v⊑w  = i⊑w

TwoChartSite : Site
TwoChartSite = record
  { Open    = Region
  ; _≤_     = _⊑_
  ; ≤-refl  = ⊑-refl
  ; ≤-trans = ⊑-trans
  }

SectionVal : Set → Region → Set
SectionVal A regI = A
SectionVal A regU = A × A
SectionVal A regV = A × A
SectionVal A regW = A × (A × A)

restrictVal : ∀ {A : Set} {R₁ R₂ : Region} → R₁ ⊑ R₂ → SectionVal A R₂ → SectionVal A R₁
restrictVal ⊑-refl s = s
restrictVal i⊑u (_ , mid) = mid
restrictVal i⊑v (mid , _) = mid
restrictVal i⊑w (_ , (mid , _)) = mid
restrictVal u⊑w (l , (mid , _)) = (l , mid)
restrictVal v⊑w (_ , (mid , r)) = (mid , r)

restrictVal-comp : ∀ {A : Set} {R₁ R₂ R₃ : Region}
                 → (p : R₁ ⊑ R₂) (q : R₂ ⊑ R₃) (s : SectionVal A R₃)
                 → restrictVal p (restrictVal q s) ≡ restrictVal (⊑-trans p q) s
restrictVal-comp ⊑-refl q s = refl
restrictVal-comp i⊑u ⊑-refl s = refl
restrictVal-comp i⊑v ⊑-refl s = refl
restrictVal-comp i⊑w ⊑-refl s = refl
restrictVal-comp u⊑w ⊑-refl s = refl
restrictVal-comp v⊑w ⊑-refl s = refl
restrictVal-comp i⊑u u⊑w (l , (mid , r)) = refl
restrictVal-comp i⊑v v⊑w (l , (mid , r)) = refl

ObservablePresheaf : Set → Presheaf TwoChartSite
ObservablePresheaf A = record
  { Section  = SectionVal A
  ; res      = restrictVal
  ; res-id   = λ _ → refl
  ; res-comp = restrictVal-comp
  }

-- Instantiating the General IndexedCover over index set I = Bool!
BoolIndexedCover : IndexedCover TwoChartSite Bool
BoolIndexedCover = record
  { W       = regW
  ; U       = λ { false → regU ; true → regV }
  ; Inter   = λ { false false → regU ; true true → regV ; false true → regI ; true false → regI }
  ; u≤w     = λ { false → u⊑w ; true → v⊑w }
  ; i≤left  = λ { false false → ⊑-refl ; true true → ⊑-refl ; false true → i⊑u ; true false → i⊑v }
  ; i≤right = λ { false false → ⊑-refl ; true true → ⊑-refl ; false true → i⊑v ; true false → i⊑u }
  }

triple-ext : ∀ {A : Set} {l₁ m₁ r₁ l₂ m₂ r₂ : A}
           → l₁ ≡ l₂ → m₁ ≡ m₂ → r₁ ≡ r₂
           → _≡_ {A = A × (A × A)} (l₁ , (m₁ , r₁)) (l₂ , (m₂ , r₂))
triple-ext refl refl refl = refl

pair-fst-eq : ∀ {A : Set} {x₁ y₁ x₂ y₂ : A} → _≡_ {A = A × A} (x₁ , y₁) (x₂ , y₂) → x₁ ≡ x₂
pair-fst-eq refl = refl

pair-snd-eq : ∀ {A : Set} {x₁ y₁ x₂ y₂ : A} → _≡_ {A = A × A} (x₁ , y₁) (x₂ , y₂) → y₁ ≡ y₂
pair-snd-eq refl = refl

-- [Theorem 4.1]: Concrete Strict-≡ IsIndexedSheaf Witness over BoolIndexedCover
S_Gluing_Sheaf : (A : Set) → IsIndexedSheaf (ObservablePresheaf A) BoolIndexedCover
S_Gluing_Sheaf A = record
  { locality = λ { (l₁ , (m₁ , r₁)) (l₂ , (m₂ , r₂)) eqs →
      triple-ext (pair-fst-eq (eqs false)) (pair-snd-eq (eqs false)) (pair-snd-eq (eqs true)) }
  ; glue = λ fam →
      let (l , mU) = IndexedCompatibleFamily.sec fam false
          (mV , r) = IndexedCompatibleFamily.sec fam true
          ov       = IndexedCompatibleFamily.coherence fam false true -- mU ≡ mV
      in (l , (mU , r)) , record
           { proj = λ { false → refl ; true → cong (λ x → (x , r)) ov }
           }
  }
