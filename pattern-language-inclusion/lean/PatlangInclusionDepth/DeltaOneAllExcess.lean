import PatlangInclusionDepth.DeltaOneCompression

/-!
# Theorems N8 & N9: Coupled `𝔽₂`-Affine Dimension Induction, Unconditional All-Length
# All-Excess Resolution of `Δ = |p| - |q| ≤ 1`, and Unconditional All-`Δ` Resolution
# of `E(q) ≤ 2` (`0 sorry`, Zero Finite Enumeration Tables)

Resolves the general one-step expansion frontier (`Δ = |p| - |q| = 1`) of Wei Luo's Pattern-Language
Inclusion Depth Conjecture (`COLT 2005` / `arXiv:2605.30389v1`, Conjecture 1) **unconditionally across
all lengths `|p| ≥ 1`, all excesses `E(p), E(q) ≥ 0`, all terminal constants, and all alphabets `|α| ≥ 2`**,
using a purely analytical coupled 3-point-XOR (`𝔽₂`-affine) induction with zero finite enumeration tables:

1. **Self-Contained `𝔽₂`-Affine (`IsXor3Closed`) Slicing & Absorption Calculus**:
   - Every binary shortest-word slice `shortestWordsFinset p` is closed under 3-point bitwise XOR
     `zipXor3 x y z = x ⊕ y ⊕ z` and has cardinality `2 ^ #var(p)`.
   - **Asymmetric Coordinate Hyperplane Slicing (`hasAffineBound_of_bit_slice`)**: if splitting `W`
     on bit `idx` bounds one half-slice by `2 ^ k` and the complementary half-slice by `2 ^ (k + 1)`,
     then every 3-point-XOR-closed subset `A ⊆ W` satisfies `|A| ≤ 2 ^ (k + 1)`.
   - **Affine Complement Absorption (`hasAffineBound_shortestSlice_union`)**: for any pattern `r` and
     set `X₂` of equal-length words with `𝔽₂`-affine bound `2 ^ k`, every 3-point-XOR-closed subset
     `A ⊆ S_Bool(r) ∪ X₂` satisfies `|A| ≤ 2 ^ max(#var(r), k + 1)`.
2. **Coupled Inductive `𝔽₂`-Affine Dimension Theorem (`coupled_affine_bound`)**:
   - `𝒜(q)` (`oneStepSlice_hasAffineBound`): every 3-point-XOR-closed subset `A ⊆ X_Bool(q)` satisfies
     `|A| ≤ 2 ^ (#var(q) + 1)`.
   - `ℬ(Q, y, b)` (`coupledUnion_hasAffineBound`): for every `y ∈ var(Q)` and `b ∈ Bool`, every
     3-point-XOR-closed subset `A ⊆ S_Bool(y :: Q) ∪ X_Bool(Q[y := b])` satisfies `|A| ≤ 2 ^ #var(Q)`.
3. **Theorem N8 (`all_alphabet_delta_one_excess_le`, `delta_le_one_all_excess_strict_monotonicity`)**:
   - Over every alphabet `α` (`a0 ≠ a1`), `|p| = |q| + 1` and `S_α(p) ⊆ X_α(q)` imply `E(q) ≤ E(p)`.
   - Consequently, whenever `|p| ≤ |q| + 1` (for arbitrary excesses `E(p), E(q) ≥ 0` and arbitrary
     lengths `|p|, |q| ≥ 1`), `L_α(p) ⊂ L_α(q) → μ(q) < μ(p)`.
4. **Theorem N9 (`excess_le_two_all_delta_strict_monotonicity`)**:
   - Combining Proposition N1 (`Δ = 0`), Theorem N8 (`Δ = 1`), and Theorem N5 (`E(p) = 0, ∀ Δ, ∀ E(q)`)
     resolves Luo's Conjecture 1 **unconditionally across all `Δ = |p| - |q| ≥ 0`, all lengths `|p| ≥ 1`,
     all alphabets `|α| ≥ 2`, all target patterns `p`, and all superset patterns `q` with `E(q) ≤ 2`**.
-/

namespace PatlangInclusionDepth

/-! ### 1. 3-Point Bitwise XOR (`zipXor3`) and Total Bit Indexing -/

/-- 3-point Boolean XOR `a ⊕ b ⊕ c` (the affine combination `a + b - c` over `𝔽₂`). -/
def xor3 (a b c : Bool) : Bool :=
  Bool.xor a (Bool.xor b c)

@[simp] theorem xor3_self (a : Bool) : xor3 a a a = a := by
  cases a <;> rfl

@[simp] theorem xor3_same_left (a b : Bool) : xor3 a a b = b := by
  cases a <;> cases b <;> rfl

@[simp] theorem xor3_same_right (a b : Bool) : xor3 a b b = a := by
  cases a <;> cases b <;> rfl

theorem xor3_invol (x u₀ u₁ : Bool) : xor3 (xor3 x u₀ u₁) u₀ u₁ = x := by
  cases x <;> cases u₀ <;> cases u₁ <;> rfl

theorem xor3_eq_not {b x y z : Bool} (hx : x = b) (hy : y = b) (hz : z = !b) :
    xor3 x y z = !b := by
  rw [hx, hy, hz]; cases b <;> rfl

theorem xor_xor3_distrib (a₁ a₂ a₃ b₁ b₂ b₃ : Bool) :
    Bool.xor (xor3 a₁ a₂ a₃) (xor3 b₁ b₂ b₃) =
      xor3 (Bool.xor a₁ b₁) (Bool.xor a₂ b₂) (Bool.xor a₃ b₃) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

/-- Coordinatewise 3-point XOR on `List Bool`. -/
def zipXor3 : List Bool → List Bool → List Bool → List Bool
  | a :: as, b :: bs, c :: cs => xor3 a b c :: zipXor3 as bs cs
  | _, _, _ => []

theorem zipXor3_length :
    ∀ (x y z : List Bool), x.length = y.length → y.length = z.length →
      (zipXor3 x y z).length = x.length
  | [], [], [], _, _ => rfl
  | _ :: as, _ :: bs, _ :: cs, hxy, hyz => by
      simp only [List.length_cons] at hxy hyz
      simp [zipXor3, zipXor3_length as bs cs (by omega) (by omega)]
  | [], _ :: _, _, hxy, _ => by simp at hxy
  | _ :: _, [], _, hxy, _ => by simp at hxy
  | _ :: _, _ :: _, [], _, hyz => by simp at hyz

theorem zipXor3_invol :
    ∀ (x u₀ u₁ : List Bool), x.length = u₀.length → u₀.length = u₁.length →
      zipXor3 (zipXor3 x u₀ u₁) u₀ u₁ = x
  | [], [], [], _, _ => rfl
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      simp only [List.length_cons] at h1 h2
      simp [zipXor3, xor3_invol, zipXor3_invol as bs cs (by omega) (by omega)]
  | [], _ :: _, _, h1, _ => by simp at h1
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _ :: _, [], _, h2 => by simp at h2

/-- Total 0-based bit lookup with fallback `false`. -/
def getBit : Nat → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | k + 1, _ :: bs => getBit k bs

theorem getBit_zipXor3 :
    ∀ (k : Nat) (x y z : List Bool),
      x.length = y.length → y.length = z.length → k < x.length →
      getBit k (zipXor3 x y z) = xor3 (getBit k x) (getBit k y) (getBit k z)
  | _, [], _, _, _, _, hk => by simp at hk
  | _, _ :: _, [], _, hxy, _, _ => by simp at hxy
  | _, _ :: _, _ :: _, [], _, hyz, _ => by simp at hyz
  | 0, a :: _, b :: _, c :: _, _, _, _ => by simp [getBit, zipXor3]
  | k + 1, _ :: as, _ :: bs, _ :: cs, hxy, hyz, hk => by
      simp only [List.length_cons] at hxy hyz hk
      exact getBit_zipXor3 k as bs cs (by omega) (by omega) (by omega)

theorem eq_of_length_eq_of_getBit_eq :
    ∀ (w₁ w₂ : List Bool), w₁.length = w₂.length →
      (∀ i < w₁.length, getBit i w₁ = getBit i w₂) → w₁ = w₂
  | [], [], _, _ => rfl
  | [], _ :: _, hlen, _ => by simp at hlen
  | _ :: _, [], hlen, _ => by simp at hlen
  | a :: as, b :: bs, hlen, hall => by
      simp only [List.length_cons] at hlen
      have h0 : a = b := hall 0 (by simp)
      have htail : as = bs := eq_of_length_eq_of_getBit_eq as bs (by omega)
        (fun i hi => hall (i + 1) (by simp; omega))
      rw [h0, htail]

theorem cons_tail_of_getBit0 {w : List Bool} {c : Bool}
    (hlen : 1 ≤ w.length) (h0 : getBit 0 w = c) :
    c :: w.tail = w := by
  cases w with
  | nil => simp at hlen
  | cons b bs =>
      simp only [getBit] at h0
      subst h0; rfl

theorem zipXor3_tail :
    ∀ (x y z : List Bool), x.length = y.length → y.length = z.length →
      (zipXor3 x y z).tail = zipXor3 x.tail y.tail z.tail
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _, _ => rfl
  | [], _ :: _, _, hxy, _ => by simp at hxy
  | _ :: _, [], _, hxy, _ => by simp at hxy
  | _ :: _, _ :: _, [], _, hyz => by simp at hyz

/-- Insert bit `c` at 0-based index `1`. -/
def insertIdx1 (c : Bool) : List Bool → List Bool
  | [] => [c]
  | w₀ :: rest => w₀ :: c :: rest

theorem insertIdx1_deleteIdx1 {w : List Bool} {c : Bool}
    (hlen : 2 ≤ w.length) (h1 : getBit 1 w = c) :
    insertIdx1 c (deleteIdx 1 w) = w := by
  cases w with
  | nil => simp at hlen
  | cons w₀ tail =>
      cases tail with
      | nil => simp at hlen
      | cons w₁ rest =>
          simp only [getBit] at h1
          subst h1
          rfl

theorem deleteIdx1_zipXor3 (x y z : List Bool)
    (hxy : x.length = y.length) (hyz : y.length = z.length) :
    deleteIdx 1 (zipXor3 x y z) = zipXor3 (deleteIdx 1 x) (deleteIdx 1 y) (deleteIdx 1 z) := by
  cases x with
  | nil =>
      cases y with
      | nil => cases z with | nil => rfl | cons _ _ => simp at hyz
      | cons _ _ => simp at hxy
  | cons a as =>
      cases y with
      | nil => simp at hxy
      | cons b bs =>
          cases z with
          | nil => simp at hyz
          | cons c cs =>
              cases as with
              | nil =>
                  cases bs with
                  | nil => cases cs with | nil => rfl | cons _ _ => simp at hyz
                  | cons _ _ => simp at hxy
              | cons a₂ as' =>
                  cases bs with
                  | nil => simp at hxy
                  | cons b₂ bs' =>
                      cases cs with
                      | nil => simp at hyz
                      | cons c₂ cs' => rfl

/-- Flip bit `0` of a Boolean word. -/
def flip0 : List Bool → List Bool
  | [] => []
  | b :: rest => (!b) :: rest

@[simp] theorem flip0_length (w : List Bool) : (flip0 w).length = w.length := by
  cases w <;> simp [flip0]

@[simp] theorem flip0_invol (w : List Bool) : flip0 (flip0 w) = w := by
  cases w <;> simp [flip0]

/-! ### 2. `IsXor3Closed`, `HasAffineBound`, and Hyperplane Slicing Calculus -/

/-- A finite set of fixed-length binary words is an `𝔽₂`-affine subspace (or empty) iff it is
    closed under 3-point bitwise XOR `x ⊕ y ⊕ z`. -/
def IsXor3Closed (A : Finset (List Bool)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, zipXor3 x y z ∈ A

/-- `HasAffineBound n W k` asserts that every word in `W` has length `n` and every
    3-point-XOR-closed finite subset `A ⊆ W` satisfies `|A| ≤ 2 ^ k`. -/
def HasAffineBound (n : Nat) (W : Set (List Bool)) (k : Nat) : Prop :=
  (∀ w ∈ W, w.length = n) ∧
  ∀ A : Finset (List Bool), (∀ w ∈ A, w ∈ W) → IsXor3Closed A → A.card ≤ 2 ^ k

private theorem pow2_pos' : ∀ k : Nat, 0 < 2 ^ k
  | 0 => by decide
  | k + 1 => by have ih := pow2_pos' k; simp [Nat.pow_succ]

private theorem pow2_mono' : ∀ {a b : Nat}, a ≤ b → 2 ^ a ≤ 2 ^ b := by
  intro a b hab
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Nat.le_refl _
  | succ b' ih =>
      by_cases hab' : a ≤ b'
      · have h1 := ih hab'; simp [Nat.pow_succ]; omega
      · have heq : a = b' + 1 := by omega
        subst heq; exact Nat.le_refl _

private theorem le_of_pow2_le {a b : Nat} (h : 2 ^ a ≤ 2 ^ b) : a ≤ b := by
  by_contra hnot
  have hgt : b + 1 ≤ a := by omega
  have hm : 2 ^ (b + 1) ≤ 2 ^ a := pow2_mono' hgt
  have hp : 0 < 2 ^ b := pow2_pos' b
  simp only [Nat.pow_succ] at hm
  omega

private theorem card_image_of_leftInvOn {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (g : α → β) (inv : β → α)
    (hinv : ∀ x ∈ S, inv (g x) = x) :
    (S.image g).card = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hinv_s : ∀ x ∈ s, inv (g x) = x :=
        fun x hx => hinv x (Finset.mem_insert_of_mem hx)
      have hnot : g a ∉ s.image g := by
        rw [Finset.mem_image]
        rintro ⟨x, hx, hgx⟩
        have h1 : inv (g x) = x := hinv_s x hx
        have h2 : inv (g a) = a := hinv a (Finset.mem_insert_self a s)
        rw [hgx, h2] at h1
        exact ha (h1 ▸ hx)
      rw [Finset.image_insert, Finset.card_insert_of_notMem hnot,
          Finset.card_insert_of_notMem ha, ih hinv_s]

theorem hasAffineBound_mono_set {n k : Nat} {W₁ W₂ : Set (List Bool)}
    (hsub : ∀ w ∈ W₁, w ∈ W₂) (hb : HasAffineBound n W₂ k) :
    HasAffineBound n W₁ k :=
  ⟨fun w hw => hb.1 w (hsub w hw),
   fun A hA hxor => hb.2 A (fun w hw => hsub w (hA w hw)) hxor⟩

theorem hasAffineBound_mono_exp {n k₁ k₂ : Nat} {W : Set (List Bool)}
    (hle : k₁ ≤ k₂) (hb : HasAffineBound n W k₁) :
    HasAffineBound n W k₂ :=
  ⟨hb.1, fun A hA hxor => Nat.le_trans (hb.2 A hA hxor) (pow2_mono' hle)⟩

theorem hasAffineBound_empty (n k : Nat) : HasAffineBound n (∅ : Set (List Bool)) k := by
  refine ⟨fun _ hw => by simp at hw, fun A hA _ => ?_⟩
  have hemp : A = ∅ := by
    ext w
    simp only [Finset.notMem_empty, iff_false]
    intro hw
    have hmem := hA w hw
    simp at hmem
  rw [hemp]
  simp

/-- Fundamental `𝔽₂`-affine hyperplane dichotomy for any functional `ℓ` commuting with `xor3`. -/
theorem xorFunc_filter_dichotomy {n : Nat} {A : Finset (List Bool)}
    (hA_len : ∀ w ∈ A, w.length = n) (hA_xor : IsXor3Closed A)
    (ℓ : List Bool → Bool)
    (hℓ : ∀ x y z : List Bool, x.length = n → y.length = n → z.length = n →
      ℓ (zipXor3 x y z) = xor3 (ℓ x) (ℓ y) (ℓ z))
    (b : Bool) :
    let A₀ := A.filter (fun w => ℓ w = b)
    let A₁ := A.filter (fun w => ℓ w = !b)
    IsXor3Closed A₀ ∧ IsXor3Closed A₁ ∧
    A.card = A₀.card + A₁.card ∧
    (∀ u₀ ∈ A₀, ∀ u₁ ∈ A₁, A₀.card = A₁.card) := by
  intro A₀ A₁
  have hxor0 : IsXor3Closed A₀ := by
    intro x hx y hy z hz
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxl⟩
    rcases Finset.mem_filter.mp hy with ⟨hyA, hyl⟩
    rcases Finset.mem_filter.mp hz with ⟨hzA, hzl⟩
    refine Finset.mem_filter.mpr ⟨hA_xor x hxA y hyA z hzA, ?_⟩
    rw [hℓ x y z (hA_len x hxA) (hA_len y hyA) (hA_len z hzA), hxl, hyl, hzl, xor3_self]
  have hxor1 : IsXor3Closed A₁ := by
    intro x hx y hy z hz
    rcases Finset.mem_filter.mp hx with ⟨hxA, hxl⟩
    rcases Finset.mem_filter.mp hy with ⟨hyA, hyl⟩
    rcases Finset.mem_filter.mp hz with ⟨hzA, hzl⟩
    refine Finset.mem_filter.mpr ⟨hA_xor x hxA y hyA z hzA, ?_⟩
    rw [hℓ x y z (hA_len x hxA) (hA_len y hyA) (hA_len z hzA), hxl, hyl, hzl, xor3_self]
  have hunion : A₀ ∪ A₁ = A := by
    ext w
    simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]
    cases ℓ w <;> cases b <;> simp
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro w hw0 hw1
    have h0 := (Finset.mem_filter.mp hw0).2
    have h1 := (Finset.mem_filter.mp hw1).2
    rw [h0] at h1
    cases b <;> simp at h1
  have hcard : A.card = A₀.card + A₁.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  refine ⟨hxor0, hxor1, hcard, ?_⟩
  intro u₀ hu₀ u₁ hu₁
  rcases Finset.mem_filter.mp hu₀ with ⟨hu0A, hu0l⟩
  rcases Finset.mem_filter.mp hu₁ with ⟨hu1A, hu1l⟩
  let g : List Bool → List Bool := fun w => zipXor3 w u₀ u₁
  have hg_sub01 : A₀.image g ⊆ A₁ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw0, rfl⟩
    rcases Finset.mem_filter.mp hw0 with ⟨hwA, hwl⟩
    refine Finset.mem_filter.mpr ⟨hA_xor w hwA u₀ hu0A u₁ hu1A, ?_⟩
    rw [hℓ w u₀ u₁ (hA_len w hwA) (hA_len u₀ hu0A) (hA_len u₁ hu1A)]
    exact xor3_eq_not hwl hu0l hu1l
  have hg_inv0 : ∀ w ∈ A₀, g (g w) = w := by
    intro w hw0
    have hwA := (Finset.mem_filter.mp hw0).1
    exact zipXor3_invol w u₀ u₁
      ((hA_len w hwA).trans (hA_len u₀ hu0A).symm)
      ((hA_len u₀ hu0A).trans (hA_len u₁ hu1A).symm)
  have hle01 : A₀.card ≤ A₁.card := by
    rw [← card_image_of_leftInvOn A₀ g g hg_inv0]
    exact Finset.card_le_card hg_sub01
  let g' : List Bool → List Bool := fun w => zipXor3 w u₁ u₀
  have hg_sub10 : A₁.image g' ⊆ A₀ := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw1, rfl⟩
    rcases Finset.mem_filter.mp hw1 with ⟨hwA, hwl⟩
    refine Finset.mem_filter.mpr ⟨hA_xor w hwA u₁ hu1A u₀ hu0A, ?_⟩
    rw [hℓ w u₁ u₀ (hA_len w hwA) (hA_len u₁ hu1A) (hA_len u₀ hu0A), hwl, hu1l, hu0l]
    cases b <;> rfl
  have hg_inv1 : ∀ w ∈ A₁, g' (g' w) = w := by
    intro w hw1
    have hwA := (Finset.mem_filter.mp hw1).1
    exact zipXor3_invol w u₁ u₀
      ((hA_len w hwA).trans (hA_len u₁ hu1A).symm)
      ((hA_len u₁ hu1A).trans (hA_len u₀ hu0A).symm)
  have hle10 : A₁.card ≤ A₀.card := by
    rw [← card_image_of_leftInvOn A₁ g' g' hg_inv1]
    exact Finset.card_le_card hg_sub10
  omega

/-- **Asymmetric Coordinate Hyperplane Slicing Lemma**:
    If bit `idx < n` splits `W` into a half-slice `{getBit idx w = b}` bounded by `2 ^ k` and a
    complementary half-slice `{getBit idx w = !b}` bounded by `2 ^ (k + 1)`, then `W` is bounded
    by `2 ^ (k + 1)`. -/
theorem hasAffineBound_of_bit_slice {n idx k : Nat} {W : Set (List Bool)}
    (hW_len : ∀ w ∈ W, w.length = n) (hidx : idx < n) (b : Bool)
    (hb0 : HasAffineBound n {w : List Bool | w ∈ W ∧ getBit idx w = b} k)
    (hb1 : HasAffineBound n {w : List Bool | w ∈ W ∧ getBit idx w = !b} (k + 1)) :
    HasAffineBound n W (k + 1) := by
  refine ⟨hW_len, fun A hA hxor => ?_⟩
  have hA_len : ∀ w ∈ A, w.length = n := fun w hw => hW_len w (hA w hw)
  have hℓ : ∀ x y z : List Bool, x.length = n → y.length = n → z.length = n →
      getBit idx (zipXor3 x y z) = xor3 (getBit idx x) (getBit idx y) (getBit idx z) := by
    intro x y z hx hy hz
    exact getBit_zipXor3 idx x y z (hx.trans hy.symm) (hy.trans hz.symm) (hx.symm ▸ hidx)
  rcases xorFunc_filter_dichotomy hA_len hxor (getBit idx) hℓ b with
    ⟨hxor0, hxor1, hcard, heq_both⟩
  let A₀ := A.filter (fun w => getBit idx w = b)
  let A₁ := A.filter (fun w => getBit idx w = !b)
  change A.card = A₀.card + A₁.card at hcard
  have hA0_ub : A₀.card ≤ 2 ^ k :=
    hb0.2 A₀ (fun w hw => ⟨hA w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩) hxor0
  have hA1_ub : A₁.card ≤ 2 ^ (k + 1) :=
    hb1.2 A₁ (fun w hw => ⟨hA w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩) hxor1
  by_cases h0_ne : ∃ u₀, u₀ ∈ A₀
  · by_cases h1_ne : ∃ u₁, u₁ ∈ A₁
    · rcases h0_ne with ⟨u₀, hu₀⟩
      rcases h1_ne with ⟨u₁, hu₁⟩
      have heq : A₀.card = A₁.card := heq_both u₀ hu₀ u₁ hu₁
      simp only [Nat.pow_succ]
      omega
    · have hA1_emp : A₁ = ∅ := by
        ext w; simp only [Finset.notMem_empty, iff_false]; intro hw; exact h1_ne ⟨w, hw⟩
      have hc1 : A₁.card = 0 := by rw [hA1_emp]; simp
      have hm : 2 ^ k ≤ 2 ^ (k + 1) := pow2_mono' (by omega)
      omega
  · have hA0_emp : A₀ = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false]; intro hw; exact h0_ne ⟨w, hw⟩
    have hc0 : A₀.card = 0 := by rw [hA0_emp]; simp
    omega

/-- Prefix-stripping lifting lemma for sets whose words all start with a fixed bit `c`. -/
theorem hasAffineBound_of_cons_sub {m k : Nat} {W W' : Set (List Bool)} (c : Bool)
    (hsub : ∀ w ∈ W, w.length = m + 1 ∧ getBit 0 w = c ∧ w.tail ∈ W')
    (hb' : HasAffineBound m W' k) :
    HasAffineBound (m + 1) W k := by
  refine ⟨fun w hw => (hsub w hw).1, fun A hA hxor => ?_⟩
  let A' := A.image List.tail
  have hinv : ∀ w ∈ A, c :: w.tail = w := by
    intro w hw
    rcases hsub w (hA w hw) with ⟨hl, h0, _⟩
    exact cons_tail_of_getBit0 (by omega) h0
  have hcard_eq : A'.card = A.card := card_image_of_leftInvOn A List.tail (fun u => c :: u) hinv
  have hA'_sub : ∀ u ∈ A', u ∈ W' := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact (hsub w (hA w hw)).2.2
  have hA'_xor : IsXor3Closed A' := by
    intro x' hx' y' hy' z' hz'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
    have hxl := (hsub x (hA x hx)).1
    have hyl := (hsub y (hA y hy)).1
    have hzl := (hsub z (hA z hz)).1
    rw [← zipXor3_tail x y z (hxl.trans hyl.symm) (hyl.trans hzl.symm)]
    exact Finset.mem_image.mpr ⟨zipXor3 x y z, hxor x hx y hy z hz, rfl⟩
  rw [← hcard_eq]
  exact hb'.2 A' hA'_sub hA'_xor

/-- Coordinate-1 deletion lifting lemma for sets whose words all satisfy `getBit 1 w = c`. -/
theorem hasAffineBound_of_deleteIdx1_sub {m k : Nat} (hm : 1 ≤ m) {W W' : Set (List Bool)}
    (c : Bool)
    (hsub : ∀ w ∈ W, w.length = m + 1 ∧ getBit 1 w = c ∧ deleteIdx 1 w ∈ W')
    (hb' : HasAffineBound m W' k) :
    HasAffineBound (m + 1) W k := by
  refine ⟨fun w hw => (hsub w hw).1, fun A hA hxor => ?_⟩
  let A' := A.image (deleteIdx 1)
  have hinv : ∀ w ∈ A, insertIdx1 c (deleteIdx 1 w) = w := by
    intro w hw
    rcases hsub w (hA w hw) with ⟨hl, h1, _⟩
    exact insertIdx1_deleteIdx1 (by omega) h1
  have hcard_eq : A'.card = A.card :=
    card_image_of_leftInvOn A (deleteIdx 1) (insertIdx1 c) hinv
  have hA'_sub : ∀ u ∈ A', u ∈ W' := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    exact (hsub w (hA w hw)).2.2
  have hA'_xor : IsXor3Closed A' := by
    intro x' hx' y' hy' z' hz'
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hz' with ⟨z, hz, rfl⟩
    have hxl := (hsub x (hA x hx)).1
    have hyl := (hsub y (hA y hy)).1
    have hzl := (hsub z (hA z hz)).1
    rw [← deleteIdx1_zipXor3 x y z (hxl.trans hyl.symm) (hyl.trans hzl.symm)]
    exact Finset.mem_image.mpr ⟨zipXor3 x y z, hxor x hx y hy z hz, rfl⟩
  rw [← hcard_eq]
  exact hb'.2 A' hA'_sub hA'_xor

/-! ### 3. Diagonal Subcube Closure & Affine Complement Absorption Lemma -/

theorem zipXor3_map_evalUnitSym (fx fy fz : Nat → Bool) :
    ∀ p : List (Sym Bool),
      zipXor3 (p.map (evalUnitSym fx)) (p.map (evalUnitSym fy)) (p.map (evalUnitSym fz)) =
        p.map (evalUnitSym (fun u => xor3 (fx u) (fy u) (fz u)))
  | [] => rfl
  | Sym.const c :: rest => by
      simp [evalUnitSym, zipXor3, xor3_self, zipXor3_map_evalUnitSym fx fy fz rest]
  | Sym.var u :: rest => by
      simp [evalUnitSym, zipXor3, zipXor3_map_evalUnitSym fx fy fz rest]

theorem shortestWordsFinset_isXor3Closed (p : List (Sym Bool)) :
    IsXor3Closed (shortestWordsFinset p) := by
  intro x hx y hy z hz
  rw [mem_shortestWordsFinset_iff, mem_shortestSlice_iff_unit false] at hx hy hz ⊢
  rcases hx with ⟨fx, rfl⟩
  rcases hy with ⟨fy, rfl⟩
  rcases hz with ⟨fz, rfl⟩
  exact ⟨fun u => xor3 (fx u) (fy u) (fz u), (zipXor3_map_evalUnitSym fx fy fz p).symm⟩

theorem hasAffineBound_shortestSlice (r : List (Sym Bool)) :
    HasAffineBound r.length (shortestSlice Bool r) (patVars r).card := by
  refine ⟨fun _ hw => hw.2, fun A hA _ => ?_⟩
  have hsub : A ⊆ shortestWordsFinset r := by
    intro w hw
    exact (mem_shortestWordsFinset_iff r w).mpr (hA w hw)
  calc A.card ≤ (shortestWordsFinset r).card := Finset.card_le_card hsub
    _ = 2 ^ (patVars r).card := shortestWordsFinset_card r

/-- Total symbol lookup with fallback `d`. -/
def getSym (d : Sym Bool) : Nat → List (Sym Bool) → Sym Bool
  | _, [] => d
  | 0, s :: _ => s
  | k + 1, _ :: ss => getSym d k ss

theorem getSym_mem (d : Sym Bool) :
    ∀ (k : Nat) (r : List (Sym Bool)), k < r.length → getSym d k r ∈ r
  | _, [], hk => by simp at hk
  | 0, s :: _, _ => List.Mem.head _
  | k + 1, _ :: ss, hk => by
      simp only [List.length_cons] at hk
      exact List.Mem.tail _ (getSym_mem d k ss (by omega))

theorem getBit_map_evalUnitSym (f : Nat → Bool) :
    ∀ (k : Nat) (r : List (Sym Bool)), k < r.length →
      getBit k (r.map (evalUnitSym f)) = evalUnitSym f (getSym (Sym.const false) k r)
  | _, [], hk => by simp at hk
  | 0, s :: _, _ => by simp [getBit, getSym]
  | k + 1, _ :: ss, hk => by
      simp only [List.length_cons] at hk
      exact getBit_map_evalUnitSym f k ss (by omega)

/-- Recover a candidate variable assignment from the first occurrence of `x` in `r` aligned with `w`. -/
def recoverVal (x : Nat) : List (Sym Bool) → List Bool → Bool
  | Sym.var y :: rs, b :: bs => if x = y then b else recoverVal x rs bs
  | Sym.const _ :: rs, _ :: bs => recoverVal x rs bs
  | _, _ => false

theorem exists_first_occ_recoverVal (x : Nat) :
    ∀ (r : List (Sym Bool)) (w : List Bool),
      w.length = r.length → Sym.var x ∈ r →
      ∃ j < r.length, getSym (Sym.const false) j r = Sym.var x ∧ recoverVal x r w = getBit j w
  | [], _, _, hmem => by cases hmem
  | _ :: _, [], hlen, _ => by simp at hlen
  | Sym.const _ :: rs, _ :: bs, hlen, hmem => by
      simp only [List.length_cons] at hlen
      simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
      rcases exists_first_occ_recoverVal x rs bs (by omega) hmem with ⟨j, hj, hsym, hrec⟩
      exact ⟨j + 1, by simp; omega, hsym, hrec⟩
  | Sym.var y :: rs, b :: bs, hlen, hmem => by
      simp only [List.length_cons] at hlen
      by_cases hxy : x = y
      · subst hxy
        exact ⟨0, by simp, rfl, by simp [recoverVal, getBit]⟩
      · simp only [List.mem_cons, Sym.var.injEq] at hmem
        have hmem_rs : Sym.var x ∈ rs := hmem.resolve_left hxy
        rcases exists_first_occ_recoverVal x rs bs (by omega) hmem_rs with ⟨j, hj, hsym, hrec⟩
        refine ⟨j + 1, by simp; omega, hsym, ?_⟩
        simp [recoverVal, hxy, getBit, hrec]

theorem exists_separating_xorFunc_of_not_mem_shortestSlice {r : List (Sym Bool)} {u₁ : List Bool}
    (hlen : u₁.length = r.length) (hnot : u₁ ∉ shortestSlice Bool r) :
    ∃ (ℓ : List Bool → Bool) (c₀ : Bool),
      (∀ x y z : List Bool, x.length = r.length → y.length = r.length → z.length = r.length →
        ℓ (zipXor3 x y z) = xor3 (ℓ x) (ℓ y) (ℓ z)) ∧
      (∀ w ∈ shortestSlice Bool r, ℓ w = c₀) ∧
      ℓ u₁ = !c₀ := by
  let f : Nat → Bool := fun x => recoverVal x r u₁
  have hne_map : u₁ ≠ r.map (evalUnitSym f) := by
    intro heq
    apply hnot
    rw [mem_shortestSlice_iff_unit false]
    exact ⟨f, heq.symm⟩
  have hex_diff : ∃ i < r.length, getBit i u₁ ≠ getBit i (r.map (evalUnitSym f)) := by
    by_contra hno
    push_neg at hno
    apply hne_map
    apply eq_of_length_eq_of_getBit_eq u₁ (r.map (evalUnitSym f)) (by simp [hlen])
    intro i hi
    exact hno i (by omega)
  rcases hex_diff with ⟨i, hi, hdiff⟩
  rw [getBit_map_evalUnitSym f i r hi] at hdiff
  cases hsym : getSym (Sym.const false) i r with
  | const c =>
      rw [hsym] at hdiff
      simp only [evalUnitSym] at hdiff
      refine ⟨getBit i, c, ?_, ?_, ?_⟩
      · intro x y z hx hy hz
        exact getBit_zipXor3 i x y z (hx.trans hy.symm) (hy.trans hz.symm) (hx.symm ▸ hi)
      · intro w hw
        rw [mem_shortestSlice_iff_unit false] at hw
        rcases hw with ⟨g, rfl⟩
        rw [getBit_map_evalUnitSym g i r hi, hsym]
        rfl
      · cases hbi : getBit i u₁ <;> cases c <;> simp_all
  | var x =>
      rw [hsym] at hdiff
      simp only [evalUnitSym] at hdiff
      have hx_mem : Sym.var x ∈ r := hsym ▸ getSym_mem (Sym.const false) i r hi
      rcases exists_first_occ_recoverVal x r u₁ hlen hx_mem with ⟨j, hj, hsym_j, hrec_j⟩
      have hij_ne : getBit i u₁ ≠ getBit j u₁ := by
        dsimp [f] at hdiff
        rwa [hrec_j] at hdiff
      refine ⟨fun v => Bool.xor (getBit i v) (getBit j v), false, ?_, ?_, ?_⟩
      · intro v₁ v₂ v₃ hv1 hv2 hv3
        dsimp only
        rw [getBit_zipXor3 i v₁ v₂ v₃ (hv1.trans hv2.symm) (hv2.trans hv3.symm) (hv1.symm ▸ hi),
            getBit_zipXor3 j v₁ v₂ v₃ (hv1.trans hv2.symm) (hv2.trans hv3.symm) (hv1.symm ▸ hj)]
        exact xor_xor3_distrib _ _ _ _ _ _
      · intro w hw
        rw [mem_shortestSlice_iff_unit false] at hw
        rcases hw with ⟨g, rfl⟩
        dsimp only
        rw [getBit_map_evalUnitSym g i r hi, getBit_map_evalUnitSym g j r hj, hsym, hsym_j]
        simp [evalUnitSym]
      · cases hbi : getBit i u₁ <;> cases hbj : getBit j u₁ <;> simp_all

/-- **Affine Complement Absorption Lemma**:
    If `X₂` has `𝔽₂`-affine bound `2 ^ k` at length `r.length`, then `shortestSlice Bool r ∪ X₂`
    has `𝔽₂`-affine bound `2 ^ max(#var(r), k + 1)`. -/
theorem hasAffineBound_shortestSlice_union (r : List (Sym Bool)) {X₂ : Set (List Bool)} {k : Nat}
    (hX₂ : HasAffineBound r.length X₂ k) :
    HasAffineBound r.length (shortestSlice Bool r ∪ X₂) (max (patVars r).card (k + 1)) := by
  have hlen_u : ∀ w ∈ shortestSlice Bool r ∪ X₂, w.length = r.length := by
    rintro w (hw | hw)
    · exact hw.2
    · exact hX₂.1 w hw
  refine ⟨hlen_u, fun A hA hxor => ?_⟩
  by_cases hsubS : ∀ w ∈ A, w ∈ shortestSlice Bool r
  · have h1 : A.card ≤ 2 ^ (patVars r).card :=
      (hasAffineBound_shortestSlice r).2 A hsubS hxor
    exact Nat.le_trans h1 (pow2_mono' (Nat.le_max_left _ _))
  · push_neg at hsubS
    rcases hsubS with ⟨u₁, hu₁A, hu₁_notS⟩
    have hu₁_len : u₁.length = r.length := hlen_u u₁ (hA u₁ hu₁A)
    rcases exists_separating_xorFunc_of_not_mem_shortestSlice hu₁_len hu₁_notS with
      ⟨ℓ, c₀, hℓ, hall_S, hu₁_val⟩
    have hA_len : ∀ w ∈ A, w.length = r.length := fun w hw => hlen_u w (hA w hw)
    rcases xorFunc_filter_dichotomy hA_len hxor ℓ hℓ c₀ with
      ⟨_, hxor1, hcard, heq_both⟩
    let A₀ := A.filter (fun w => ℓ w = c₀)
    let A₁ := A.filter (fun w => ℓ w = !c₀)
    change A.card = A₀.card + A₁.card at hcard
    have hA₁_sub : ∀ w ∈ A₁, w ∈ X₂ := by
      intro w hw1
      rcases Finset.mem_filter.mp hw1 with ⟨hwA, hwl⟩
      rcases hA w hwA with hwS | hwX
      · have hc := hall_S w hwS
        rw [hc] at hwl
        cases c₀ <;> simp at hwl
      · exact hwX
    have hA₁_ub : A₁.card ≤ 2 ^ k := hX₂.2 A₁ hA₁_sub hxor1
    have hu₁_mem1 : u₁ ∈ A₁ := Finset.mem_filter.mpr ⟨hu₁A, hu₁_val⟩
    have hA_le_kp1 : A.card ≤ 2 ^ (k + 1) := by
      by_cases h0_ne : ∃ u₀, u₀ ∈ A₀
      · rcases h0_ne with ⟨u₀, hu₀⟩
        have heq : A₀.card = A₁.card := heq_both u₀ hu₀ u₁ hu₁_mem1
        simp only [Nat.pow_succ]; omega
      · have hA0_emp : A₀ = ∅ := by
          ext w; simp only [Finset.notMem_empty, iff_false]; intro hw; exact h0_ne ⟨w, hw⟩
        have hc0 : A₀.card = 0 := by rw [hA0_emp]; simp
        have hm : 2 ^ k ≤ 2 ^ (k + 1) := pow2_mono' (by omega)
        omega
    exact Nat.le_trans hA_le_kp1 (pow2_mono' (Nat.le_max_right _ _))

/-! ### 4. Variable Substitution (`substVar`), Head-Singleton Flip, and Slice Decompositions -/

def substVarSym (x : Nat) (b : Bool) : Sym Bool → Sym Bool
  | Sym.const c => Sym.const c
  | Sym.var u   => if u = x then Sym.const b else Sym.var u

def substVar (q : List (Sym Bool)) (x : Nat) (b : Bool) : List (Sym Bool) :=
  q.map (substVarSym x b)

@[simp] theorem substVar_length (q : List (Sym Bool)) (x : Nat) (b : Bool) :
    (substVar q x b).length = q.length := by
  simp [substVar]

private theorem audit_substVar_cons (s : Sym Bool) (q : List (Sym Bool)) (x : Nat) (b : Bool) : substVar (s::q) x b = substVarSym x b s :: substVar q x b := rfl

theorem patVars_substVar :
    ∀ (q : List (Sym Bool)) (x : Nat) (b : Bool),
      patVars (substVar q x b) = (patVars q).erase x
  | [], _, _ => by simp [substVar, patVars]
  | Sym.const c :: rest, x, b => by
      simp [audit_substVar_cons, substVarSym, patVars, patVars_substVar rest x b]
  | Sym.var u :: rest, x, b => by
      by_cases hux : u = x
      · simp [audit_substVar_cons, substVarSym, hux, patVars, patVars_substVar rest x b,
          Finset.erase_insert_eq_erase]
      · simp only [audit_substVar_cons, substVarSym, hux, ↓reduceIte, patVars,
          patVars_substVar rest x b]
        ext v
        simp only [Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hne, hm⟩)
          · exact ⟨hux, Or.inl rfl⟩
          · exact ⟨hne, Or.inr hm⟩
        · rintro ⟨hne, rfl | hm⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hne, hm⟩

theorem card_patVars_substVar_of_mem {q : List (Sym Bool)} {x : Nat}
    (hx : x ∈ patVars q) (b : Bool) :
    (patVars (substVar q x b)).card + 1 = (patVars q).card := by
  rw [patVars_substVar]
  exact Finset.card_erase_add_one hx

theorem substVar_of_notMem :
    ∀ {q : List (Sym Bool)} {x : Nat} (b : Bool), x ∉ patVars q → substVar q x b = q
  | [], _, _, _ => rfl
  | Sym.const c :: rest, x, b, hnot => by
      simp only [patVars_const] at hnot
      simp [audit_substVar_cons, substVarSym, substVar_of_notMem b hnot]
  | Sym.var u :: rest, x, b, hnot => by
      simp only [patVars_var, Finset.mem_insert, not_or] at hnot
      have hux : u ≠ x := Ne.symm hnot.1
      simp [audit_substVar_cons, substVarSym, hux, substVar_of_notMem b hnot.2]

theorem evalPat_substVar_of_eq (h : GroundSubst Bool) (x : Nat) (b : Bool)
    (hhx : h.toFun x = [b]) :
    ∀ q : List (Sym Bool), evalPat h (substVar q x b) = evalPat h q
  | [] => rfl
  | Sym.const c :: rest => by
      simp [audit_substVar_cons, substVarSym, evalPat, evalSym, evalPat_substVar_of_eq h x b hhx rest]
  | Sym.var u :: rest => by
      by_cases hux : u = x
      · simp [audit_substVar_cons, substVarSym, hux, evalPat, evalSym, hhx,
          evalPat_substVar_of_eq h x b hhx rest]
      · simp [audit_substVar_cons, substVarSym, hux, evalPat, evalSym,
          evalPat_substVar_of_eq h x b hhx rest]

theorem evalPat_length_ge_add_varCount_mul (h : GroundSubst Bool) (x : Nat) :
    ∀ q : List (Sym Bool),
      q.length + varCount x q * ((h.toFun x).length - 1) ≤ (evalPat h q).length
  | [] => by simp [varCount, evalPat]
  | Sym.const _ :: rest => by
      have ih := evalPat_length_ge_add_varCount_mul h x rest
      simp only [List.length_cons, varCount, evalPat, evalSym, List.length_append,
        List.length_singleton]
      omega
  | Sym.var u :: rest => by
      have ih := evalPat_length_ge_add_varCount_mul h x rest
      have hu_pos : 1 ≤ (h.toFun u).length := List.length_pos_iff.mpr (h.nonempty u)
      simp only [List.length_cons, varCount, evalPat, evalSym, List.length_append]
      by_cases hux : u = x
      · rw [hux] at hu_pos ⊢
        simp only [↓reduceIte, Nat.add_mul, Nat.one_mul]
        omega
      · simp only [hux, ↓reduceIte, Nat.zero_add]
        omega

theorem length_var_eq_one_of_oneStep_repeated {h : GroundSubst Bool} {q : List (Sym Bool)}
    {x : Nat} (hlen : (evalPat h q).length = q.length + 1) (hrep : 2 ≤ varCount x q) :
    (h.toFun x).length = 1 := by
  have hge := evalPat_length_ge_add_varCount_mul h x q
  have hx_pos : 1 ≤ (h.toFun x).length := List.length_pos_iff.mpr (h.nonempty x)
  have hmul : 2 * ((h.toFun x).length - 1) ≤ varCount x q * ((h.toFun x).length - 1) :=
    Nat.mul_le_mul_right _ hrep
  omega

theorem oneStepSlice_const_cons {c : Bool} {q' : List (Sym Bool)} {w : List Bool}
    (hw : w ∈ oneStepSlice Bool (Sym.const c :: q')) :
    w.length = q'.length + 2 ∧ getBit 0 w = c ∧ w.tail ∈ oneStepSlice Bool q' := by
  rcases hw with ⟨⟨h, rfl⟩, hlen⟩
  simp only [evalPat, evalSym, List.singleton_append, List.length_cons, List.tail_cons] at hlen ⊢
  refine ⟨by omega, rfl, ⟨h, rfl⟩, by omega⟩

theorem oneStepSlice_rep_var_cons {x : Nat} {q' : List (Sym Bool)} (hx : x ∈ patVars q')
    {w : List Bool} (hw : w ∈ oneStepSlice Bool (Sym.var x :: q')) :
    w.length = q'.length + 2 ∧ w.tail ∈ oneStepSlice Bool (substVar q' x (getBit 0 w)) := by
  rcases hw with ⟨⟨h, rfl⟩, hlen⟩
  have hvc_pos : 1 ≤ varCount x q' := varCount_pos_of_mem_patVars hx
  have hrep : 2 ≤ varCount x (Sym.var x :: q') := by
    simp [varCount]; omega
  have hhx1 : (h.toFun x).length = 1 := length_var_eq_one_of_oneStep_repeated hlen hrep
  rcases list_len_eq_one hhx1 with ⟨c, hhc⟩
  have heval : evalPat h (Sym.var x :: q') = c :: evalPat h q' := by
    simp [evalPat, evalSym, hhc]
  rw [heval] at hlen ⊢
  simp only [List.length_cons, getBit, List.tail_cons] at hlen ⊢
  refine ⟨by omega, ⟨h, evalPat_substVar_of_eq h x c hhc q'⟩, ?_⟩
  simp [substVar_length]; omega

theorem map_evalUnitSym_substVar (f : Nat → Bool) (y : Nat) (c : Bool) (hfy : f y = c) :
    ∀ Q : List (Sym Bool), (substVar Q y c).map (evalUnitSym f) = Q.map (evalUnitSym f)
  | [] => rfl
  | Sym.const _ :: rest => by
      simp [audit_substVar_cons, substVarSym, evalUnitSym, map_evalUnitSym_substVar f y c hfy rest]
  | Sym.var u :: rest => by
      by_cases huy : u = y
      · simp [audit_substVar_cons, substVarSym, huy, evalUnitSym, hfy,
          map_evalUnitSym_substVar f y c hfy rest]
      · simp [audit_substVar_cons, substVarSym, huy, evalUnitSym,
          map_evalUnitSym_substVar f y c hfy rest]

theorem shortestSlice_var_cons_slice {y : Nat} {Q : List (Sym Bool)} {w : List Bool} {c : Bool}
    (hw : w ∈ shortestSlice Bool (Sym.var y :: Q)) (h0 : getBit 0 w = c) :
    w.length = Q.length + 1 ∧ w.tail ∈ shortestSlice Bool (substVar Q y c) := by
  rw [mem_shortestSlice_iff_unit false] at hw
  rcases hw with ⟨f, rfl⟩
  simp only [List.map_cons, evalUnitSym, getBit, List.tail_cons, List.length_cons,
    List.length_map] at h0 ⊢
  refine ⟨trivial, ?_⟩
  rw [mem_shortestSlice_iff_unit false]
  exact ⟨f, map_evalUnitSym_substVar f y c h0 Q⟩

theorem map_evalUnitSym_congr_notMem {f₁ f₂ : Nat → Bool} :
    ∀ {l : List (Sym Bool)} {x : Nat}, x ∉ patVars l →
      (∀ v, v ≠ x → f₁ v = f₂ v) →
      l.map (evalUnitSym f₁) = l.map (evalUnitSym f₂)
  | [], _, _, _ => rfl
  | Sym.const _ :: rs, _, hn, heq => by
      simp only [patVars_const] at hn
      simp [evalUnitSym, map_evalUnitSym_congr_notMem hn heq]
  | Sym.var v :: rs, x, hn, heq => by
      simp only [patVars_var, Finset.mem_insert, not_or] at hn
      have hvx : v ≠ x := Ne.symm hn.1
      simp [evalUnitSym, heq v hvx, map_evalUnitSym_congr_notMem hn.2 heq]

theorem shortestSlice_const_substVar_sub {Q' : List (Sym Bool)} {y : Nat} {c : Bool}
    {u : List Bool} (hu : u ∈ shortestSlice Bool (Sym.const c :: substVar Q' y c)) :
    u ∈ shortestSlice Bool (Sym.var y :: Q') := by
  rw [mem_shortestSlice_iff_unit false] at hu ⊢
  rcases hu with ⟨f, rfl⟩
  let f' : Nat → Bool := fun v => if v = y then c else f v
  refine ⟨f', ?_⟩
  have hy_not : y ∉ patVars (substVar Q' y c) := by rw [patVars_substVar]; simp
  have hcongr : (substVar Q' y c).map (evalUnitSym f') = (substVar Q' y c).map (evalUnitSym f) :=
    map_evalUnitSym_congr_notMem hy_not (fun v hv => by simp [f', hv])
  have hsub : (substVar Q' y c).map (evalUnitSym f') = Q'.map (evalUnitSym f') :=
    map_evalUnitSym_substVar f' y c (by simp [f']) Q'
  simp [evalUnitSym, f', ← hsub, hcongr]

theorem shortestSlice_var_substVar_sub {Q' : List (Sym Bool)} {z y : Nat} (hzy : z ≠ y)
    {c : Bool} {u : List Bool} (hu : u ∈ shortestSlice Bool (Sym.var z :: substVar Q' y c)) :
    u ∈ shortestSlice Bool (Sym.var z :: Q') := by
  rw [mem_shortestSlice_iff_unit false] at hu ⊢
  rcases hu with ⟨f, rfl⟩
  let f' : Nat → Bool := fun v => if v = y then c else f v
  refine ⟨f', ?_⟩
  have hy_not : y ∉ patVars (substVar Q' y c) := by rw [patVars_substVar]; simp
  have hcongr : (substVar Q' y c).map (evalUnitSym f') = (substVar Q' y c).map (evalUnitSym f) :=
    map_evalUnitSym_congr_notMem hy_not (fun v hv => by simp [f', hv])
  have hsub : (substVar Q' y c).map (evalUnitSym f') = Q'.map (evalUnitSym f') :=
    map_evalUnitSym_substVar f' y c (by simp [f']) Q'
  simp [evalUnitSym, f', hzy, ← hsub, hcongr]

theorem flip0_mem_oneStepSlice_head_singleton {z : Nat} {R : List (Sym Bool)}
    (hz : z ∉ patVars R) {w : List Bool}
    (hw : w ∈ oneStepSlice Bool (Sym.var z :: R)) :
    flip0 w ∈ oneStepSlice Bool (Sym.var z :: R) := by
  rcases hw with ⟨⟨h, rfl⟩, hlen⟩
  cases hvz : h.toFun z with
  | nil => exact absurd hvz (h.nonempty z)
  | cons c t =>
      let h' : GroundSubst Bool :=
        { toFun := fun u => if u = z then (!c) :: t else h.toFun u
          nonempty := fun u => by split_ifs <;> simp [h.nonempty u] }
      have hcongr : evalPat h' R = evalPat h R :=
        evalPat_congr_on_vars (fun u hu => by
          have huz : u ≠ z := fun heq => hz (heq ▸ hu)
          simp [h', huz])
      refine ⟨⟨h', ?_⟩, by rw [flip0_length]; exact hlen⟩
      simp [evalPat, evalSym, hvz, flip0, h', hcongr]

/-- Head-singleton `w₀`-flip halving lemma: if `z ∉ patVars R` and `oneStepSlice Bool (z :: R)`
    has `𝔽₂`-affine bound `2 ^ (k + 1)`, then each half-slice `{getBit 0 w = b}` has bound `2 ^ k`. -/
theorem hasAffineBound_head_singleton_slice {z : Nat} {R : List (Sym Bool)}
    (hz : z ∉ patVars R) {k : Nat}
    (hb : HasAffineBound (R.length + 2) (oneStepSlice Bool (Sym.var z :: R)) (k + 1))
    (b : Bool) :
    HasAffineBound (R.length + 2)
      {w : List Bool | w ∈ oneStepSlice Bool (Sym.var z :: R) ∧ getBit 0 w = b} k := by
  refine ⟨fun w hw => hb.1 w hw.1, fun A₀ hA₀ hxor₀ => ?_⟩
  let A₁ := A₀.image flip0
  let A := A₀ ∪ A₁
  have hdisj : Disjoint A₀ A₁ := by
    rw [Finset.disjoint_left]
    intro w hw0 hw1
    rcases Finset.mem_image.mp hw1 with ⟨u, hu0, rfl⟩
    have hw_b : getBit 0 (flip0 u) = b := (hA₀ _ hw0).2
    have hu_len : u.length = R.length + 2 := hb.1 u (hA₀ u hu0).1
    have hu_b : getBit 0 u = b := (hA₀ u hu0).2
    cases u with
    | nil => simp at hu_len
    | cons c rest =>
        simp only [getBit] at hu_b
        simp only [flip0, getBit] at hw_b
        rw [hu_b] at hw_b
        cases b <;> simp at hw_b
  have hA₁_card : A₁.card = A₀.card :=
    card_image_of_leftInvOn A₀ flip0 flip0 (fun w _ => flip0_invol w)
  have hA_card : A.card = 2 * A₀.card := by
    dsimp [A]
    rw [Finset.card_union_of_disjoint hdisj, hA₁_card]
    omega
  have hA_sub : ∀ w ∈ A, w ∈ oneStepSlice Bool (Sym.var z :: R) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw0 | hw1
    · exact (hA₀ w hw0).1
    · rcases Finset.mem_image.mp hw1 with ⟨u, hu0, rfl⟩
      exact flip0_mem_oneStepSlice_head_singleton hz (hA₀ u hu0).1
  have hbase_of_mem : ∀ w ∈ A, ∃ w₀ ∈ A₀, w = w₀ ∨ w = flip0 w₀ := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw0 | hw1
    · exact ⟨w, hw0, Or.inl rfl⟩
    · rcases Finset.mem_image.mp hw1 with ⟨u, hu0, rfl⟩
      exact ⟨u, hu0, Or.inr rfl⟩
  have hA_xor : IsXor3Closed A := by
    intro x hx y hy u hu
    rcases hbase_of_mem x hx with ⟨x₀, hx₀, hx_eq⟩
    rcases hbase_of_mem y hy with ⟨y₀, hy₀, hy_eq⟩
    rcases hbase_of_mem u hu with ⟨u₀, hu₀, hu_eq⟩
    have hv₀_mem : zipXor3 x₀ y₀ u₀ ∈ A₀ := hxor₀ x₀ hx₀ y₀ hy₀ u₀ hu₀
    have hx0_cons : b :: x₀.tail = x₀ :=
      cons_tail_of_getBit0 (by have l := hb.1 x₀ (hA₀ x₀ hx₀).1; omega) (hA₀ x₀ hx₀).2
    have hy0_cons : b :: y₀.tail = y₀ :=
      cons_tail_of_getBit0 (by have l := hb.1 y₀ (hA₀ y₀ hy₀).1; omega) (hA₀ y₀ hy₀).2
    have hu0_cons : b :: u₀.tail = u₀ :=
      cons_tail_of_getBit0 (by have l := hb.1 u₀ (hA₀ u₀ hu₀).1; omega) (hA₀ u₀ hu₀).2
    have hv₀_eq : zipXor3 x₀ y₀ u₀ = b :: zipXor3 x₀.tail y₀.tail u₀.tail := by
      conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
      simp [zipXor3, xor3_self]
    have hsplit : zipXor3 x y u = zipXor3 x₀ y₀ u₀ ∨ zipXor3 x y u = flip0 (zipXor3 x₀ y₀ u₀) := by
      rcases hx_eq with rfl | rfl <;> rcases hy_eq with rfl | rfl <;> rcases hu_eq with rfl | rfl
      · exact Or.inl rfl
      · right; rw [hv₀_eq]; conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
        simp only [flip0, zipXor3, List.cons.injEq, eq_self, and_true]; cases b <;> rfl
      · right; rw [hv₀_eq]; conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
        simp only [flip0, zipXor3, List.cons.injEq, eq_self, and_true]; cases b <;> rfl
      · left; rw [hv₀_eq]; conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
        simp only [flip0, zipXor3, List.cons.injEq, eq_self, and_true]; cases b <;> rfl
      · right; rw [hv₀_eq]; conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
        simp only [flip0, zipXor3, List.cons.injEq, eq_self, and_true]; cases b <;> rfl
      · left; rw [hv₀_eq]; conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
        simp only [flip0, zipXor3, List.cons.injEq, eq_self, and_true]; cases b <;> rfl
      · left; rw [hv₀_eq]; conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
        simp only [flip0, zipXor3, List.cons.injEq, eq_self, and_true]; cases b <;> rfl
      · right; rw [hv₀_eq]; conv_lhs => rw [← hx0_cons, ← hy0_cons, ← hu0_cons]
        simp only [flip0, zipXor3, List.cons.injEq, eq_self, and_true]; cases b <;> rfl
    rcases hsplit with heq | heq
    · rw [heq]; exact Finset.mem_union_left _ hv₀_mem
    · rw [heq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hv₀_mem, rfl⟩)
  have hA_ub : A.card ≤ 2 ^ (k + 1) := hb.2 A hA_sub hA_xor
  simp only [Nat.pow_succ] at hA_ub
  omega

/-! ### 5. Modular Step Lemmas for `𝒜(q)` and `ℬ(Q, y, b)` -/

private theorem stepA_const (c : Bool) (q' : List (Sym Bool))
    (ih_q' : HasAffineBound (q'.length + 1) (oneStepSlice Bool q') ((patVars q').card + 1)) :
    HasAffineBound ((Sym.const c :: q').length + 1)
      (oneStepSlice Bool (Sym.const c :: q'))
      ((patVars (Sym.const c :: q')).card + 1) := by
  have hsub : ∀ w ∈ oneStepSlice Bool (Sym.const c :: q'),
      w.length = (q'.length + 1) + 1 ∧ getBit 0 w = c ∧ w.tail ∈ oneStepSlice Bool q' :=
    fun _ hw => oneStepSlice_const_cons hw
  simpa [patVars] using hasAffineBound_of_cons_sub c hsub ih_q'

private theorem stepA_rep {x₁ : Nat} {q' : List (Sym Bool)} (hx₁_in : x₁ ∈ patVars q')
    (ih_sub : ∀ c : Bool,
      HasAffineBound (q'.length + 1)
        (oneStepSlice Bool (substVar q' x₁ c))
        ((patVars (substVar q' x₁ c)).card + 1)) :
    HasAffineBound ((Sym.var x₁ :: q').length + 1)
      (oneStepSlice Bool (Sym.var x₁ :: q'))
      ((patVars (Sym.var x₁ :: q')).card + 1) := by
  have hW_len : ∀ w ∈ oneStepSlice Bool (Sym.var x₁ :: q'), w.length = q'.length + 2 :=
    fun _ hw => hw.2
  have hslice : ∀ c : Bool,
      HasAffineBound (q'.length + 2)
        {w : List Bool | w ∈ oneStepSlice Bool (Sym.var x₁ :: q') ∧ getBit 0 w = c}
        (patVars (Sym.var x₁ :: q')).card := by
    intro c
    have hsub_ih := ih_sub c
    have hcard_eq : (patVars (substVar q' x₁ c)).card + 1 =
        (patVars (Sym.var x₁ :: q')).card := by
      rw [card_patVars_substVar_of_mem hx₁_in c]
      simp [patVars, Finset.insert_eq_of_mem hx₁_in]
    rw [hcard_eq] at hsub_ih
    refine hasAffineBound_of_cons_sub c ?_ hsub_ih
    rintro w ⟨hw, h0⟩
    rcases oneStepSlice_rep_var_cons hx₁_in hw with ⟨hl, htail⟩
    rw [h0] at htail
    exact ⟨hl, h0, htail⟩
  exact hasAffineBound_of_bit_slice hW_len (by omega) false
    (hslice false)
    (hasAffineBound_mono_exp (by omega) (hslice true))

private theorem stepA_sing_nil (x₁ : Nat) :
    HasAffineBound (([Sym.var x₁] : List (Sym Bool)).length + 1)
      (oneStepSlice Bool [Sym.var x₁])
      ((patVars ([Sym.var x₁] : List (Sym Bool))).card + 1) := by
  have hsub2 : ∀ w ∈ oneStepSlice Bool [Sym.var x₁],
      w ∈ shortestSlice Bool [Sym.var 0, Sym.var 1] := by
    intro w hw
    rcases list_len_eq_two hw.2 with ⟨c₀, c₁, rfl⟩
    rw [mem_shortestSlice_iff_unit false]
    exact ⟨fun i => if i = 0 then c₀ else c₁, rfl⟩
  have hcard_lhs : (patVars ([Sym.var 0, Sym.var 1] : List (Sym Bool))).card = 2 := by decide
  have hcard_rhs : (patVars ([Sym.var x₁] : List (Sym Bool))).card + 1 = 2 := by simp [patVars]
  have hb2 := hasAffineBound_shortestSlice [Sym.var 0, Sym.var 1]
  rw [hcard_lhs, ← hcard_rhs] at hb2
  exact hasAffineBound_mono_set hsub2 hb2

private theorem stepA_sing_const {x₁ : Nat} (c : Bool) {R' : List (Sym Bool)}
    (hx₁_R : x₁ ∉ patVars R')
    (ih_R : HasAffineBound (R'.length + 2)
      (oneStepSlice Bool (Sym.var x₁ :: R'))
      ((patVars (Sym.var x₁ :: R')).card + 1)) :
    HasAffineBound ((Sym.var x₁ :: Sym.const c :: R').length + 1)
      (oneStepSlice Bool (Sym.var x₁ :: Sym.const c :: R'))
      ((patVars (Sym.var x₁ :: Sym.const c :: R')).card + 1) := by
  have hW_len : ∀ w ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.const c :: R'),
      w.length = R'.length + 3 := fun _ hw => hw.2
  have hb_nc : HasAffineBound (R'.length + 3)
      {w : List Bool | w ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.const c :: R') ∧ getBit 1 w = !c}
      (patVars (Sym.var x₁ :: Sym.const c :: R')).card := by
    let r_exp := Sym.var x₁ :: Sym.const (!c) :: Sym.const c :: R'
    have hr_vars : patVars r_exp = patVars (Sym.var x₁ :: Sym.const c :: R') := by
      simp [r_exp, patVars]
    have hr_len : r_exp.length = R'.length + 3 := by simp [r_exp]
    have hb_r := hasAffineBound_shortestSlice r_exp
    rw [hr_len, hr_vars] at hb_r
    refine hasAffineBound_mono_set ?_ hb_r
    rintro w ⟨⟨⟨h, rfl⟩, hlen⟩, h1⟩
    simp only [evalPat, evalSym, List.singleton_append,
      List.length_append, List.length_cons] at hlen h1 ⊢
    have hR_ge := evalPat_length_ge h R'
    have hx_pos := List.length_pos_iff.mpr (h.nonempty x₁)
    by_cases hx2 : (h.toFun x₁).length = 2
    · rcases list_len_eq_two hx2 with ⟨c₀, c₁, hhx⟩
      rw [hhx] at hlen h1 ⊢
      simp only [List.cons_append, List.nil_append, getBit] at h1
      subst h1
      have hR_eq : (evalPat h R').length = R'.length := by simp at hlen; omega
      rcases exists_unit_eval_of_eq_length false h R' hR_eq with ⟨f, hf⟩
      rw [mem_shortestSlice_iff_unit false]
      let f' : Nat → Bool := fun u => if u = x₁ then c₀ else f u
      refine ⟨f', ?_⟩
      have hmapR : R'.map (evalUnitSym f') = R'.map (evalUnitSym f) :=
        map_evalUnitSym_congr_notMem hx₁_R (fun v hv => by simp [f', hv])
      simp [r_exp, evalUnitSym, f', hmapR, hf]
    · rcases list_len_eq_one (l := h.toFun x₁) (by omega) with ⟨c₀, hhx⟩
      rw [hhx] at h1
      simp only [List.cons_append, List.nil_append, getBit] at h1
      cases c <;> simp at h1
  have hb_c : HasAffineBound (R'.length + 3)
      {w : List Bool | w ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.const c :: R') ∧ getBit 1 w = c}
      ((patVars (Sym.var x₁ :: Sym.const c :: R')).card + 1) := by
    have hpv_eq : patVars (Sym.var x₁ :: R') =
        patVars (Sym.var x₁ :: Sym.const c :: R') := by simp [patVars]
    have h_ih' := ih_R
    rw [hpv_eq] at h_ih'
    refine hasAffineBound_of_deleteIdx1_sub (m := R'.length + 2) (by omega) c ?_ h_ih'
    rintro w ⟨⟨⟨h, rfl⟩, hlen⟩, h1⟩
    refine ⟨hlen, h1, ?_⟩
    simp only [evalPat, evalSym, List.singleton_append,
      List.length_append, List.length_cons] at hlen h1 ⊢
    have hR_ge := evalPat_length_ge h R'
    have hx_pos := List.length_pos_iff.mpr (h.nonempty x₁)
    by_cases hx2 : (h.toFun x₁).length = 2
    · rcases list_len_eq_two hx2 with ⟨c₀, c₁, hhx⟩
      rw [hhx] at hlen h1 ⊢
      simp only [List.cons_append, List.nil_append, getBit] at h1
      subst h1
      exact ⟨⟨h, by simp [evalPat, evalSym, hhx, deleteIdx]⟩,
        by simp [deleteIdx] at hlen ⊢; omega⟩
    · rcases list_len_eq_one (l := h.toFun x₁) (by omega) with ⟨c₀, hhx⟩
      rw [hhx] at hlen ⊢
      exact ⟨⟨h, by simp [evalPat, evalSym, hhx, deleteIdx]⟩,
        by simp [deleteIdx] at hlen ⊢; omega⟩
  exact hasAffineBound_of_bit_slice (n := R'.length + 3) (idx := 1) hW_len (by omega) (!c) hb_nc (by simpa using hb_c)

private theorem stepA_sing_adj {x₁ x₂ : Nat} {R' : List (Sym Bool)}
    (hx₁_ne_x₂ : x₁ ≠ x₂) (hx₁_R : x₁ ∉ patVars R') (hx₂_in : x₂ ∉ patVars R')
    (ih_R : HasAffineBound (R'.length + 2)
      (oneStepSlice Bool (Sym.var x₁ :: R'))
      ((patVars (Sym.var x₁ :: R')).card + 1)) :
    HasAffineBound ((Sym.var x₁ :: Sym.var x₂ :: R').length + 1)
      (oneStepSlice Bool (Sym.var x₁ :: Sym.var x₂ :: R'))
      ((patVars (Sym.var x₁ :: Sym.var x₂ :: R')).card + 1) := by
  have hW_len : ∀ w ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.var x₂ :: R'),
      w.length = R'.length + 3 := fun _ hw => hw.2
  have hpv_eq : (patVars (Sym.var x₁ :: R')).card + 1 =
      (patVars (Sym.var x₁ :: Sym.var x₂ :: R')).card := by
    have hx₂_not : x₂ ∉ patVars (Sym.var x₁ :: R') := by
      simp [patVars, hx₁_ne_x₂.symm, hx₂_in]
    have hins : patVars (Sym.var x₁ :: Sym.var x₂ :: R') =
        insert x₂ (patVars (Sym.var x₁ :: R')) := by
      ext v; simp [patVars, or_left_comm]
    rw [hins, Finset.card_insert_of_notMem hx₂_not]
  have h_ih' := ih_R
  rw [hpv_eq] at h_ih'
  have hslice1 : ∀ c₁ : Bool,
      HasAffineBound (R'.length + 3)
        {w : List Bool |
          w ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.var x₂ :: R') ∧ getBit 1 w = c₁}
        (patVars (Sym.var x₁ :: Sym.var x₂ :: R')).card := by
    intro c₁
    refine hasAffineBound_of_deleteIdx1_sub (m := R'.length + 2) (by omega) c₁ ?_ h_ih'
    rintro w ⟨hw, h1⟩
    have hwl : w.length = ([] ++ [Sym.var x₁, Sym.var x₂] ++ R').length + 1 := by
      simpa using hw.2
    have hdel : deleteIdx 1 w ∈ oneStepSlice Bool (Sym.var x₁ :: R') := by
      have hiff := mem_oneStepSlice_adj_singleton_iff
        (q₁ := ([] : List (Sym Bool))) (q₂ := R')
        hx₁_ne_x₂ (by simp [patVars]) hx₁_R (by simp [patVars]) hx₂_in hwl
      simpa using hiff.mp (by simpa using hw)
    exact ⟨hw.2, h1, hdel⟩
  exact hasAffineBound_of_bit_slice (n := R'.length + 3) (idx := 1) hW_len (by omega) false
    (hslice1 false)
    (hasAffineBound_mono_exp (by omega) (hslice1 true))

private theorem stepA_sing_rep {x₁ x₂ : Nat} {R' : List (Sym Bool)}
    (hx₁_ne_x₂ : x₁ ≠ x₂) (hx₁_R : x₁ ∉ patVars R') (hx₂_in : x₂ ∈ patVars R')
    (ih_B : ∀ c₁ : Bool,
      HasAffineBound (R'.length + 1)
        (shortestSlice Bool (Sym.var x₂ :: R') ∪ oneStepSlice Bool (substVar R' x₂ c₁))
        (patVars R').card) :
    HasAffineBound ((Sym.var x₁ :: Sym.var x₂ :: R').length + 1)
      (oneStepSlice Bool (Sym.var x₁ :: Sym.var x₂ :: R'))
      ((patVars (Sym.var x₁ :: Sym.var x₂ :: R')).card + 1) := by
  have hW_len : ∀ w ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.var x₂ :: R'),
      w.length = R'.length + 3 := fun _ hw => hw.2
  have hpv_card : (patVars R').card + 1 =
      (patVars (Sym.var x₁ :: Sym.var x₂ :: R')).card := by
    simp [patVars, Finset.insert_eq_of_mem hx₂_in, Finset.card_insert_of_notMem hx₁_R]
  have hslice0 : ∀ c₀ : Bool,
      HasAffineBound (R'.length + 3)
        {w : List Bool |
          w ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.var x₂ :: R') ∧ getBit 0 w = c₀}
        (patVars (Sym.var x₁ :: Sym.var x₂ :: R')).card := by
    intro c₀
    let W₀ := {u : List Bool |
      c₀ :: u ∈ oneStepSlice Bool (Sym.var x₁ :: Sym.var x₂ :: R')}
    have hW₀_len : ∀ u ∈ W₀, u.length = R'.length + 2 := by
      intro u hu
      have hl := hu.2
      simp only [List.length_cons] at hl
      omega
    have hslice1 : ∀ c₁ : Bool,
        HasAffineBound (R'.length + 2)
          {u : List Bool | u ∈ W₀ ∧ getBit 0 u = c₁}
          (patVars R').card := by
      intro c₁
      refine hasAffineBound_of_cons_sub c₁ ?_ (ih_B c₁)
      rintro u ⟨huW₀, hu0⟩
      have hul : u.length = R'.length + 2 := hW₀_len u huW₀
      refine ⟨hul, hu0, ?_⟩
      rcases huW₀ with ⟨⟨h, hh⟩, htot_len⟩
      have hvc2 : 2 ≤ varCount x₂ (Sym.var x₁ :: Sym.var x₂ :: R') := by
        have hp := varCount_pos_of_mem_patVars hx₂_in
        simp [varCount, hx₁_ne_x₂, hx₁_ne_x₂.symm]; omega
      have hlen_eval : (evalPat h (Sym.var x₁ :: Sym.var x₂ :: R')).length =
          (Sym.var x₁ :: Sym.var x₂ :: R').length + 1 := by
        rw [hh]; exact htot_len
      have hhx₂ : (h.toFun x₂).length = 1 :=
        length_var_eq_one_of_oneStep_repeated hlen_eval hvc2
      rcases list_len_eq_one hhx₂ with ⟨bx, hhbx⟩
      have hR_ge := evalPat_length_ge h R'
      have hx₁_pos := List.length_pos_iff.mpr (h.nonempty x₁)
      simp only [evalPat, evalSym, hhbx, List.singleton_append] at hh hlen_eval
      by_cases hx₁_2 : (h.toFun x₁).length = 2
      · rcases list_len_eq_two hx₁_2 with ⟨b₀, b₁, hhb₁⟩
        rw [hhb₁] at hh hlen_eval
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hh
        rcases hh with ⟨_, rfl⟩
        simp only [getBit, List.tail_cons] at hu0 ⊢
        left
        have hR_eq : (evalPat h R').length = R'.length := by
          simp at hlen_eval; omega
        have hbx : evalPat h (Sym.var x₂ :: R') = bx :: evalPat h R' := by
          simp [evalPat, evalSym, hhbx]
        exact ⟨⟨h, hbx⟩, by simp [hR_eq]⟩
      · have hx₁_1 : (h.toFun x₁).length = 1 := by simp at hlen_eval; omega
        rcases list_len_eq_one hx₁_1 with ⟨b₀, hhb₁⟩
        rw [hhb₁] at hh hlen_eval
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at hh
        rcases hh with ⟨_, rfl⟩
        simp only [getBit, List.tail_cons] at hu0 ⊢
        rw [hu0] at hhbx
        right
        refine ⟨⟨h, evalPat_substVar_of_eq h x₂ c₁ hhbx R'⟩, ?_⟩
        simp at hlen_eval ⊢
        omega
    have hW₀_bound : HasAffineBound (R'.length + 2) W₀ ((patVars R').card + 1) :=
      hasAffineBound_of_bit_slice hW₀_len (by omega) false
        (hslice1 false)
        (hasAffineBound_mono_exp (by omega) (hslice1 true))
    rw [hpv_card] at hW₀_bound
    refine hasAffineBound_of_cons_sub c₀ ?_ hW₀_bound
    rintro w ⟨hw, h0⟩
    have hwl : w.length = R'.length + 3 := hW_len w hw
    have hcons : c₀ :: w.tail = w := cons_tail_of_getBit0 (by omega) h0
    exact ⟨hwl, h0, by dsimp [W₀]; rwa [hcons]⟩
  exact hasAffineBound_of_bit_slice hW_len (by omega) false
    (hslice0 false)
    (hasAffineBound_mono_exp (by omega) (hslice0 true))

private theorem stepB_const_same {y : Nat} (b : Bool) {Q' : List (Sym Bool)}
    (hy_Q' : y ∈ patVars Q')
    (ih_B : HasAffineBound (Q'.length + 1)
      (shortestSlice Bool (Sym.var y :: Q') ∪ oneStepSlice Bool (substVar Q' y b))
      (patVars Q').card) :
    HasAffineBound ((Sym.const b :: Q').length + 1)
      (shortestSlice Bool (Sym.var y :: Sym.const b :: Q') ∪
        oneStepSlice Bool (substVar (Sym.const b :: Q') y b))
      (patVars (Sym.const b :: Q')).card := by
  let Q := Sym.const b :: Q'
  let Y := shortestSlice Bool (Sym.var y :: Q) ∪ oneStepSlice Bool (substVar Q y b)
  let d := (patVars Q).card
  have hy_in : y ∈ patVars Q := by simp [Q, patVars, hy_Q']
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨y, hy_in⟩
  have hd_eq : (d - 1) + 1 = d := by omega
  have hd_Q' : (patVars Q').card = d := by simp [d, Q, patVars]
  have hY_len : ∀ w ∈ Y, w.length = Q'.length + 2 := by
    rintro w (hw | hw)
    · simpa [Q] using hw.2
    · simpa [Q, substVar_length] using hw.2
  have hPn_card : (patVars (substVar Q y (!b))).card = d - 1 := by
    have hc := card_patVars_substVar_of_mem hy_in (!b)
    dsimp [d] at hc ⊢; omega
  have hb_nb : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = !b} (d - 1) := by
    have hSn := hasAffineBound_shortestSlice (substVar Q y (!b))
    have hSn_len : (substVar Q y (!b)).length = Q'.length + 1 := by simp [Q]
    rw [hSn_len, hPn_card] at hSn
    refine hasAffineBound_of_cons_sub (!b) ?_ hSn
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · exact (shortestSlice_var_cons_slice hwS h0).2
    · have h0b : getBit 0 w = b :=
        (oneStepSlice_const_cons (by simpa [Q, substVar, substVarSym] using hwX)).2.1
      rw [h0b] at h0; cases b <;> simp at h0
  have hb_b : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = b} d := by
    have hB_ih := ih_B
    rw [hd_Q'] at hB_ih
    refine hasAffineBound_of_cons_sub b ?_ hB_ih
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · left
      have ht := (shortestSlice_var_cons_slice hwS h0).2
      exact shortestSlice_const_substVar_sub (by simpa [Q, substVar, substVarSym] using ht)
    · right
      exact (oneStepSlice_const_cons (by simpa [Q, substVar, substVarSym] using hwX)).2.2
  have hfin := hasAffineBound_of_bit_slice hY_len (by omega) (!b) hb_nb
    (by simp only [Bool.not_not]; rw [hd_eq]; exact hb_b)
  rwa [hd_eq] at hfin

private theorem stepB_const_opp {y : Nat} (b : Bool) {Q' : List (Sym Bool)}
    (hy_Q' : y ∈ patVars Q')
    (ih_B : HasAffineBound (Q'.length + 1)
      (shortestSlice Bool (Sym.var y :: Q') ∪ oneStepSlice Bool (substVar Q' y b))
      (patVars Q').card) :
    HasAffineBound ((Sym.const (!b) :: Q').length + 1)
      (shortestSlice Bool (Sym.var y :: Sym.const (!b) :: Q') ∪
        oneStepSlice Bool (substVar (Sym.const (!b) :: Q') y b))
      (patVars (Sym.const (!b) :: Q')).card := by
  let Q := Sym.const (!b) :: Q'
  let Y := shortestSlice Bool (Sym.var y :: Q) ∪ oneStepSlice Bool (substVar Q y b)
  let d := (patVars Q).card
  have hy_in : y ∈ patVars Q := by simp [Q, patVars, hy_Q']
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨y, hy_in⟩
  have hd_eq : (d - 1) + 1 = d := by omega
  have hd_Q' : (patVars Q').card = d := by simp [d, Q, patVars]
  have hY_len : ∀ w ∈ Y, w.length = Q'.length + 2 := by
    rintro w (hw | hw)
    · simpa [Q] using hw.2
    · simpa [Q, substVar_length] using hw.2
  have hP_card : (patVars (substVar Q y b)).card = d - 1 := by
    have hc := card_patVars_substVar_of_mem hy_in b
    dsimp [d] at hc ⊢; omega
  have hb_b : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = b} (d - 1) := by
    have hSp := hasAffineBound_shortestSlice (substVar Q y b)
    have hSp_len : (substVar Q y b).length = Q'.length + 1 := by simp [Q]
    rw [hSp_len, hP_card] at hSp
    refine hasAffineBound_of_cons_sub b ?_ hSp
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · exact (shortestSlice_var_cons_slice hwS h0).2
    · have h0nb : getBit 0 w = !b :=
        (oneStepSlice_const_cons (by simpa [Q, substVar, substVarSym] using hwX)).2.1
      rw [h0] at h0nb; cases b <;> simp at h0nb
  have hb_nb : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = !b} d := by
    have hB_ih := ih_B
    rw [hd_Q'] at hB_ih
    refine hasAffineBound_of_cons_sub (!b) ?_ hB_ih
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · left
      have ht := (shortestSlice_var_cons_slice hwS h0).2
      exact shortestSlice_const_substVar_sub (by simpa [Q, substVar, substVarSym] using ht)
    · right
      exact (oneStepSlice_const_cons (by simpa [Q, substVar, substVarSym] using hwX)).2.2
  have hfin := hasAffineBound_of_bit_slice hY_len (by omega) b hb_b
    (by rw [hd_eq]; exact hb_nb)
  rwa [hd_eq] at hfin

private theorem stepB_var_same (y : Nat) (b : Bool) (Q' : List (Sym Bool))
    (ih_A : HasAffineBound ((Sym.var y :: Q').length + 1)
      (oneStepSlice Bool (Sym.var y :: Q'))
      ((patVars (Sym.var y :: Q')).card + 1))
    (ih_B : y ∈ patVars Q' →
      HasAffineBound (Q'.length + 1)
        (shortestSlice Bool (Sym.var y :: Q') ∪ oneStepSlice Bool (substVar Q' y b))
        (patVars Q').card) :
    HasAffineBound ((Sym.var y :: Q').length + 1)
      (shortestSlice Bool (Sym.var y :: Sym.var y :: Q') ∪
        oneStepSlice Bool (substVar (Sym.var y :: Q') y b))
      (patVars (Sym.var y :: Q')).card := by
  let Q := Sym.var y :: Q'
  let Y := shortestSlice Bool (Sym.var y :: Q) ∪ oneStepSlice Bool (substVar Q y b)
  let d := (patVars Q).card
  have hy_in : y ∈ patVars Q := by simp [Q, patVars]
  have hd_pos : 1 ≤ d := Finset.card_pos.mpr ⟨y, hy_in⟩
  have hd_eq : (d - 1) + 1 = d := by omega
  have hY_len : ∀ w ∈ Y, w.length = Q'.length + 2 := by
    rintro w (hw | hw)
    · simpa [Q] using hw.2
    · simpa [Q, substVar_length] using hw.2
  have hPn_card : (patVars (substVar Q y (!b))).card = d - 1 := by
    have hc := card_patVars_substVar_of_mem hy_in (!b)
    dsimp [d] at hc ⊢; omega
  have hb_nb : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = !b} (d - 1) := by
    have hSn := hasAffineBound_shortestSlice (substVar Q y (!b))
    have hSn_len : (substVar Q y (!b)).length = Q'.length + 1 := by simp [Q]
    rw [hSn_len, hPn_card] at hSn
    refine hasAffineBound_of_cons_sub (!b) ?_ hSn
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · exact (shortestSlice_var_cons_slice hwS h0).2
    · have h0b : getBit 0 w = b :=
        (oneStepSlice_const_cons (by simpa [Q, substVar, substVarSym] using hwX)).2.1
      rw [h0] at h0b; cases b <;> simp at h0b
  have hb_b : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = b} d := by
    by_cases hy_Q' : y ∈ patVars Q'
    · have hd_Q' : (patVars Q').card = d := by
        simp [d, Q, patVars, Finset.insert_eq_of_mem hy_Q']
      have hB_ih := ih_B hy_Q'
      rw [hd_Q'] at hB_ih
      refine hasAffineBound_of_cons_sub b ?_ hB_ih
      rintro w ⟨hwY, h0⟩
      refine ⟨hY_len w hwY, h0, ?_⟩
      rcases hwY with hwS | hwX
      · left
        have ht := (shortestSlice_var_cons_slice hwS h0).2
        exact shortestSlice_const_substVar_sub (by simpa [Q, substVar, substVarSym] using ht)
      · right
        exact (oneStepSlice_const_cons (by simpa [Q, substVar, substVarSym] using hwX)).2.2
    · have hhalf := hasAffineBound_head_singleton_slice hy_Q' ih_A b
      refine hasAffineBound_mono_set ?_ hhalf
      rintro w ⟨hwY, h0⟩
      refine ⟨?_, h0⟩
      have hwl : w.length = Q'.length + 2 := hY_len w hwY
      have hcons : b :: w.tail = w := cons_tail_of_getBit0 (by omega) h0
      have hsub_id : substVar Q' y b = Q' := substVar_of_notMem b hy_Q'
      rcases hwY with hwS | hwX
      · have ht := (shortestSlice_var_cons_slice hwS h0).2
        have hQ_sub : substVar Q y b = Sym.const b :: Q' := by
          simp [Q, substVar, substVarSym]
          exact hsub_id
        rw [hQ_sub, mem_shortestSlice_iff_unit false] at ht
        rcases ht with ⟨f, hf⟩
        simp only [List.map_cons, evalUnitSym] at hf
        let h_bb : GroundSubst Bool :=
          { toFun := fun v => if v = y then [b, b] else [f v]
            nonempty := fun v => by split_ifs <;> simp }
        refine ⟨⟨h_bb, ?_⟩, hwl⟩
        have hc_Q' : evalPat h_bb Q' = Q'.map (evalUnitSym f) := by
          rw [← evalPat_unitSubst]
          exact evalPat_congr_on_vars (fun v hv => by
            have hvy : v ≠ y := fun e => hy_Q' (e ▸ hv)
            simp [h_bb, unitSubst, hvy])
        rw [← hcons, ← hf, ← hc_Q']
        simp [evalPat, evalSym, h_bb]
      · have hQ_sub : substVar Q y b = Sym.const b :: Q' := by
          simp [Q, substVar, substVarSym]
          exact hsub_id
        rw [hQ_sub] at hwX
        have htailX : w.tail ∈ oneStepSlice Bool Q' := (oneStepSlice_const_cons hwX).2.2
        rcases htailX with ⟨⟨h, hh⟩, _⟩
        let h_b : GroundSubst Bool :=
          { toFun := fun v => if v = y then [b] else h.toFun v
            nonempty := fun v => by split_ifs <;> simp [h.nonempty v] }
        refine ⟨⟨h_b, ?_⟩, hwl⟩
        have hc_Q' : evalPat h_b Q' = evalPat h Q' :=
          evalPat_congr_on_vars (fun v hv => by
            have hvy : v ≠ y := fun e => hy_Q' (e ▸ hv)
            simp [h_b, hvy])
        rw [← hcons, ← hh, ← hc_Q']
        simp [evalPat, evalSym, h_b]
  have hfin := hasAffineBound_of_bit_slice hY_len (by omega) (!b) hb_nb
    (by simp only [Bool.not_not]; rw [hd_eq]; exact hb_b)
  rwa [hd_eq] at hfin

private theorem stepB_var_other_rep {u y : Nat} (b : Bool) {Q' : List (Sym Bool)}
    (huy : u ≠ y) (hy_Q' : y ∈ patVars Q') (hu_Q' : u ∈ patVars Q')
    (ih_B : HasAffineBound ((substVar Q' y b).length + 1)
      (shortestSlice Bool (Sym.var u :: substVar Q' y b) ∪
        oneStepSlice Bool (substVar (substVar Q' y b) u b))
      (patVars (substVar Q' y b)).card)
    (ih_A : HasAffineBound ((substVar (substVar Q' y b) u (!b)).length + 1)
      (oneStepSlice Bool (substVar (substVar Q' y b) u (!b)))
      ((patVars (substVar (substVar Q' y b) u (!b))).card + 1)) :
    HasAffineBound ((Sym.var u :: Q').length + 1)
      (shortestSlice Bool (Sym.var y :: Sym.var u :: Q') ∪
        oneStepSlice Bool (substVar (Sym.var u :: Q') y b))
      (patVars (Sym.var u :: Q')).card := by
  let Q := Sym.var u :: Q'
  let Y := shortestSlice Bool (Sym.var y :: Q) ∪ oneStepSlice Bool (substVar Q y b)
  let d := (patVars Q).card
  let Rb := substVar Q' y b
  have hy_in : y ∈ patVars Q := by simp [Q, patVars, hy_Q']
  have hu_in : u ∈ patVars Q := by simp [Q, patVars]
  have hd_ge2 : 2 ≤ d := by
    have hsub2 : ({u, y} : Finset Nat) ⊆ patVars Q := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hu_in
      · exact hy_in
    have hc2 : ({u, y} : Finset Nat).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huy])]; simp
    have hle := Finset.card_le_card hsub2
    rw [hc2] at hle
    exact hle
  have hd_eq : (d - 1) + 1 = d := by omega
  have hd_Q' : (patVars Q').card = d := by simp [d, Q, patVars, Finset.insert_eq_of_mem hu_Q']
  have hY_len : ∀ w ∈ Y, w.length = Q'.length + 2 := by
    rintro w (hw | hw)
    · simpa [Q] using hw.2
    · simpa [Q, substVar_length] using hw.2
  have hu_Rb : u ∈ patVars Rb := by
    rw [patVars_substVar]
    exact Finset.mem_erase.mpr ⟨huy, hu_Q'⟩
  have hRb_card : (patVars Rb).card = d - 1 := by
    have hc := card_patVars_substVar_of_mem hy_Q' b
    dsimp [Rb] at hc ⊢; omega
  have hP_eq : substVar Q y b = Sym.var u :: Rb := by
    simp [Q, Rb, substVar, substVarSym, huy]
  have hb_b : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = b} (d - 1) := by
    have hB_ih := ih_B
    change HasAffineBound (Rb.length + 1)
      (shortestSlice Bool (Sym.var u :: Rb) ∪ oneStepSlice Bool (substVar Rb u b))
      (patVars Rb).card at hB_ih
    have hRb_len : Rb.length + 1 = Q'.length + 1 := by simp [Rb]
    rw [hRb_card, hRb_len] at hB_ih
    refine hasAffineBound_of_cons_sub b ?_ hB_ih
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · left
      have ht := (shortestSlice_var_cons_slice hwS h0).2
      rwa [hP_eq] at ht
    · right
      rw [hP_eq] at hwX
      have ht := (oneStepSlice_rep_var_cons hu_Rb hwX).2
      rwa [h0] at ht
  have hb_nb : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = !b} d := by
    let r₅ := Sym.var u :: substVar Q' y (!b)
    let q₅ := substVar Rb u (!b)
    have hu_Rn : u ∈ patVars (substVar Q' y (!b)) := by
      rw [patVars_substVar]
      exact Finset.mem_erase.mpr ⟨huy, hu_Q'⟩
    have hr₅_card : (patVars r₅).card = d - 1 := by
      have hc := card_patVars_substVar_of_mem hy_Q' (!b)
      simp only [r₅, patVars, Finset.insert_eq_of_mem hu_Rn]
      omega
    have hq₅_card : (patVars q₅).card + 1 = d - 1 := by
      have hc := card_patVars_substVar_of_mem hu_Rb (!b)
      dsimp [q₅] at hc ⊢; omega
    have hA_q₅ := ih_A
    change HasAffineBound (q₅.length + 1) (oneStepSlice Bool q₅) ((patVars q₅).card + 1) at hA_q₅
    have hq₅_len : q₅.length + 1 = r₅.length := by simp [q₅, Rb, r₅]
    rw [hq₅_len, hq₅_card] at hA_q₅
    have habs := hasAffineBound_shortestSlice_union r₅ hA_q₅
    have hmax_eq : max (patVars r₅).card ((d - 1) + 1) = d := by
      rw [hr₅_card]; omega
    have hr₅_len : r₅.length = Q'.length + 1 := by simp [r₅]
    rw [hmax_eq, hr₅_len] at habs
    refine hasAffineBound_of_cons_sub (!b) ?_ habs
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · left
      have ht := (shortestSlice_var_cons_slice hwS h0).2
      have hPn_eq : substVar Q y (!b) = r₅ := by simp [Q, r₅, substVar, substVarSym, huy]
      rwa [hPn_eq] at ht
    · right
      rw [hP_eq] at hwX
      have ht := (oneStepSlice_rep_var_cons hu_Rb hwX).2
      rwa [h0] at ht
  have hfin := hasAffineBound_of_bit_slice hY_len (by omega) b hb_b
    (by rw [hd_eq]; exact hb_nb)
  rwa [hd_eq] at hfin

private theorem stepB_var_other_sing {u y : Nat} (b : Bool) {Q' : List (Sym Bool)}
    (huy : u ≠ y) (hy_Q' : y ∈ patVars Q') (hu_Q' : u ∉ patVars Q')
    (ih_A_P : HasAffineBound ((Sym.var u :: substVar Q' y b).length + 1)
      (oneStepSlice Bool (Sym.var u :: substVar Q' y b))
      ((patVars (Sym.var u :: substVar Q' y b)).card + 1))
    (ih_A_Rb : HasAffineBound ((substVar Q' y b).length + 1)
      (oneStepSlice Bool (substVar Q' y b))
      ((patVars (substVar Q' y b)).card + 1)) :
    HasAffineBound ((Sym.var u :: Q').length + 1)
      (shortestSlice Bool (Sym.var y :: Sym.var u :: Q') ∪
        oneStepSlice Bool (substVar (Sym.var u :: Q') y b))
      (patVars (Sym.var u :: Q')).card := by
  let Q := Sym.var u :: Q'
  let Y := shortestSlice Bool (Sym.var y :: Q) ∪ oneStepSlice Bool (substVar Q y b)
  let d := (patVars Q).card
  let Rb := substVar Q' y b
  have hy_in : y ∈ patVars Q := by simp [Q, patVars, hy_Q']
  have hu_in : u ∈ patVars Q := by simp [Q, patVars]
  have hd_ge2 : 2 ≤ d := by
    have hsub2 : ({u, y} : Finset Nat) ⊆ patVars Q := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hu_in
      · exact hy_in
    have hc2 : ({u, y} : Finset Nat).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [huy])]; simp
    have hle := Finset.card_le_card hsub2
    rw [hc2] at hle
    exact hle
  have hd_eq : (d - 1) + 1 = d := by omega
  have hd_Q' : (patVars Q').card = d - 1 := by
    have hc : d = (patVars Q').card + 1 := by
      simp only [d, Q, patVars_var, Finset.card_insert_of_notMem hu_Q']
    omega
  have hY_len : ∀ w ∈ Y, w.length = Q'.length + 2 := by
    rintro w (hw | hw)
    · simpa [Q] using hw.2
    · simpa [Q, substVar_length] using hw.2
  have hu_not_Rb : u ∉ patVars Rb := by
    rw [patVars_substVar]
    intro hm
    exact hu_Q' (Finset.mem_of_mem_erase hm)
  have hP_eq : substVar Q y b = Sym.var u :: Rb := by
    simp [Q, Rb, substVar, substVarSym, huy]
  have hP_card : (patVars (Sym.var u :: Rb)).card = d - 1 := by
    rw [← hP_eq]
    have hc := card_patVars_substVar_of_mem hy_in b
    dsimp [d] at hc ⊢; omega
  have hb_b : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = b} (d - 1) := by
    have hA_P := ih_A_P
    change HasAffineBound (Rb.length + 2)
      (oneStepSlice Bool (Sym.var u :: Rb))
      ((patVars (Sym.var u :: Rb)).card + 1) at hA_P
    rw [hP_card] at hA_P
    have hhalf := hasAffineBound_head_singleton_slice hu_not_Rb hA_P b
    have hRb_len2 : Rb.length + 2 = Q'.length + 2 := by simp [Rb]
    rw [hRb_len2] at hhalf
    refine hasAffineBound_mono_set ?_ hhalf
    rintro w ⟨hwY, h0⟩
    refine ⟨?_, h0⟩
    have hwl : w.length = Q'.length + 2 := hY_len w hwY
    rcases hwY with hwS | hwX
    · have hcons : b :: w.tail = w := cons_tail_of_getBit0 (by omega) h0
      have ht := (shortestSlice_var_cons_slice hwS h0).2
      rw [hP_eq, mem_shortestSlice_iff_unit false] at ht
      rcases ht with ⟨f, hf⟩
      let h_uf : GroundSubst Bool :=
        { toFun := fun v => if v = u then [b, f u] else [f v]
          nonempty := fun v => by split_ifs <;> simp }
      refine ⟨⟨h_uf, ?_⟩, by simp [Rb, hwl]⟩
      have hc_Rb : evalPat h_uf Rb = Rb.map (evalUnitSym f) := by
        rw [← evalPat_unitSubst]
        exact evalPat_congr_on_vars (fun v hv => by
          have hvu : v ≠ u := fun e => hu_not_Rb (e ▸ hv)
          simp [h_uf, unitSubst, hvu])
      simp only [List.map_cons, evalUnitSym] at hf
      rw [← hcons, ← hf, ← hc_Rb]
      simp [evalPat, evalSym, h_uf]
    · rwa [hP_eq] at hwX
  have hb_nb : HasAffineBound (Q'.length + 2)
      {w : List Bool | w ∈ Y ∧ getBit 0 w = !b} d := by
    have hRb_card2 : (patVars Rb).card + 1 = d - 1 := by
      rw [← hd_Q']
      exact card_patVars_substVar_of_mem hy_Q' b
    have hA_Rb := ih_A_Rb
    change HasAffineBound (Rb.length + 1) (oneStepSlice Bool Rb) ((patVars Rb).card + 1) at hA_Rb
    have hRb_len : Rb.length + 1 = Q.length := by simp [Rb, Q]
    rw [hRb_len, hRb_card2] at hA_Rb
    have habs := hasAffineBound_shortestSlice_union Q hA_Rb
    have hmax_eq : max (patVars Q).card ((d - 1) + 1) = d := by
      change max d ((d - 1) + 1) = d
      omega
    have hQ_len : Q.length = Q'.length + 1 := rfl
    rw [hmax_eq, hQ_len] at habs
    refine hasAffineBound_of_cons_sub (!b) ?_ habs
    rintro w ⟨hwY, h0⟩
    refine ⟨hY_len w hwY, h0, ?_⟩
    rcases hwY with hwS | hwX
    · left
      have ht := (shortestSlice_var_cons_slice hwS h0).2
      have hPn_eq : substVar Q y (!b) = Sym.var u :: substVar Q' y (!b) := by
        simp [Q, substVar, substVarSym, huy]
      rw [hPn_eq] at ht
      exact shortestSlice_var_substVar_sub huy ht
    · rw [hP_eq] at hwX
      rcases hwX with ⟨⟨h, rfl⟩, hlen⟩
      simp only [evalPat, evalSym, List.length_append, List.length_cons] at hlen h0 ⊢
      have hRb_ge := evalPat_length_ge h Rb
      have hu_pos := List.length_pos_iff.mpr (h.nonempty u)
      by_cases hu2 : (h.toFun u).length = 2
      · left
        rcases list_len_eq_two hu2 with ⟨c₀, c₁, hhu⟩
        rw [hhu] at hlen h0 ⊢
        simp only [List.cons_append, List.nil_append, List.tail_cons]
        have hRb_eq : (evalPat h Rb).length = Rb.length := by simp at hlen; omega
        rcases exists_unit_eval_of_eq_length false h Rb hRb_eq with ⟨f, hf⟩
        have hmem_uRb : c₁ :: evalPat h Rb ∈ shortestSlice Bool (Sym.var u :: Rb) := by
          rw [mem_shortestSlice_iff_unit false]
          let f' : Nat → Bool := fun v => if v = u then c₁ else f v
          refine ⟨f', ?_⟩
          have hmRb : Rb.map (evalUnitSym f') = Rb.map (evalUnitSym f) :=
            map_evalUnitSym_congr_notMem hu_not_Rb (fun v hv => by simp [f', hv])
          simp [evalUnitSym, f', hmRb, hf]
        exact shortestSlice_var_substVar_sub huy hmem_uRb
      · right
        have hu1 : (h.toFun u).length = 1 := by omega
        rcases list_len_eq_one hu1 with ⟨c₀, hhu⟩
        rw [hhu] at hlen ⊢
        simp only [List.singleton_append, List.tail_cons]
        exact ⟨⟨h, rfl⟩, by simp at hlen; omega⟩
  have hfin := hasAffineBound_of_bit_slice hY_len (by omega) b hb_b
    (by rw [hd_eq]; exact hb_nb)
  rwa [hd_eq] at hfin

/-! ### 6. Coupled Inductive `𝔽₂`-Affine Dimension Theorem (`coupled_affine_bound`) -/

/-- **Coupled Inductive `𝔽₂`-Affine Dimension Theorem**:
    For every combined measure `N : Nat`:
    1. `𝒜(q)`: if `2 * |q| ≤ N`, then `HasAffineBound (|q| + 1) (oneStepSlice Bool q) (#var(q) + 1)`;
    2. `ℬ(Q, y, b)`: if `2 * |Q| + 1 ≤ N` and `y ∈ patVars Q`, then
       `HasAffineBound (|Q| + 1) (shortestSlice Bool (y :: Q) ∪ oneStepSlice Bool (Q[y := b])) #var(Q)`. -/
theorem coupled_affine_bound :
    ∀ N : Nat,
      (∀ q : List (Sym Bool), 2 * q.length ≤ N →
        HasAffineBound (q.length + 1) (oneStepSlice Bool q) ((patVars q).card + 1)) ∧
      (∀ (Q : List (Sym Bool)) (y : Nat) (b : Bool),
        2 * Q.length + 1 ≤ N → y ∈ patVars Q →
        HasAffineBound (Q.length + 1)
          (shortestSlice Bool (Sym.var y :: Q) ∪ oneStepSlice Bool (substVar Q y b))
          (patVars Q).card) := by
  intro N
  induction N with
  | zero =>
      refine ⟨?_, ?_⟩
      · intro q hq0
        have hnil : q = [] := List.length_eq_zero_iff.mp (by omega)
        subst hnil
        have hemp : ∀ w ∈ oneStepSlice Bool ([] : List (Sym Bool)), w ∈ (∅ : Set (List Bool)) := by
          rintro w ⟨⟨h, rfl⟩, hlen⟩
          simp [evalPat] at hlen
        exact hasAffineBound_mono_set hemp (hasAffineBound_empty 1 1)
      · intro Q _ _ hQ0
        omega
  | succ N' ih =>
      refine ⟨?_, ?_⟩
      · intro q hq_le
        by_cases hq_prev : 2 * q.length ≤ N'
        · exact ih.1 q hq_prev
        · cases q with
          | nil => simp at hq_prev
          | cons s₁ q' =>
              cases s₁ with
              | const c =>
                  exact stepA_const c q' (ih.1 q' (by simp at hq_le hq_prev; omega))
              | var x₁ =>
                  by_cases hx₁_in : x₁ ∈ patVars q'
                  · exact stepA_rep hx₁_in
                      (fun c => by simpa only [substVar_length] using ih.1 (substVar q' x₁ c) (by simp at hq_le hq_prev ⊢; omega))
                  · cases q' with
                    | nil => exact stepA_sing_nil x₁
                    | cons s₂ R' =>
                        cases s₂ with
                        | const c =>
                            have hx₁_R : x₁ ∉ patVars R' := by simpa [patVars] using hx₁_in
                            exact stepA_sing_const c hx₁_R
                              (ih.1 (Sym.var x₁ :: R') (by simp at hq_le hq_prev ⊢; omega))
                        | var x₂ =>
                            have hx₁_ne_x₂ : x₁ ≠ x₂ := fun heq =>
                              hx₁_in (by subst heq; simp [patVars])
                            have hx₁_R : x₁ ∉ patVars R' := fun hm =>
                              hx₁_in (by simp [patVars, hm])
                            by_cases hx₂_in : x₂ ∈ patVars R'
                            · exact stepA_sing_rep hx₁_ne_x₂ hx₁_R hx₂_in
                                (fun c₁ => ih.2 R' x₂ c₁ (by simp at hq_le hq_prev; omega) hx₂_in)
                            · exact stepA_sing_adj hx₁_ne_x₂ hx₁_R hx₂_in
                                (ih.1 (Sym.var x₁ :: R') (by simp at hq_le hq_prev ⊢; omega))
      · intro Q y b hQ_le hy_in
        by_cases hQ_prev : 2 * Q.length + 1 ≤ N'
        · exact ih.2 Q y b hQ_prev hy_in
        · cases Q with
          | nil => simp [patVars] at hy_in
          | cons q₁ Q_tail =>
              cases Q_tail with
              | nil =>
                  have hq₁_eq : q₁ = Sym.var y := by
                    cases q₁ with
                    | const _ => simp [patVars] at hy_in
                    | var u =>
                        simp only [patVars, Finset.mem_insert, Finset.notMem_empty,
                          or_false] at hy_in
                        rw [hy_in]
                  subst hq₁_eq
                  have hsub_yy : ∀ w ∈ shortestSlice Bool [Sym.var y, Sym.var y] ∪
                      oneStepSlice Bool (substVar [Sym.var y] y b),
                      w ∈ shortestSlice Bool [Sym.var y, Sym.var y] := by
                    rintro w (hw | hw)
                    · exact hw
                    · rcases hw with ⟨⟨h, rfl⟩, hlen⟩
                      simp [substVar, substVarSym, evalPat, evalSym] at hlen
                  have hcard_yy : (patVars ([Sym.var y, Sym.var y] : List (Sym Bool))).card =
                      (patVars ([Sym.var y] : List (Sym Bool))).card := by
                    simp [patVars]
                  have hb_yy := hasAffineBound_shortestSlice [Sym.var y, Sym.var y]
                  rw [hcard_yy] at hb_yy
                  exact hasAffineBound_mono_set hsub_yy hb_yy
              | cons q₂ Q_rest =>
                  cases q₁ with
                  | const c =>
                      have hy_Q' : y ∈ patVars (q₂ :: Q_rest) := by simpa [patVars] using hy_in
                      by_cases hcb : c = b
                      · subst c
                        exact stepB_const_same b hy_Q'
                          (ih.2 (q₂ :: Q_rest) y b (by simp at hQ_le hQ_prev ⊢; omega) hy_Q')
                      · have hc_eq : c = !b := by cases c <;> cases b <;> simp_all
                        subst hc_eq
                        exact stepB_const_opp b hy_Q'
                          (ih.2 (q₂ :: Q_rest) y b (by simp at hQ_le hQ_prev ⊢; omega) hy_Q')
                  | var u =>
                      by_cases huy : u = y
                      · subst u
                        exact stepB_var_same y b (q₂ :: Q_rest)
                          (ih.1 (Sym.var y :: q₂ :: Q_rest) (by simp at hQ_le hQ_prev ⊢; omega))
                          (fun hy_Q' => ih.2 (q₂ :: Q_rest) y b
                            (by simp at hQ_le hQ_prev ⊢; omega) hy_Q')
                      · have hy_Q' : y ∈ patVars (q₂ :: Q_rest) := by
                          simp only [patVars, Finset.mem_insert] at hy_in
                          exact hy_in.resolve_left (Ne.symm huy)
                        by_cases hu_Q' : u ∈ patVars (q₂ :: Q_rest)
                        · have hu_Rb : u ∈ patVars (substVar (q₂ :: Q_rest) y b) := by
                            rw [patVars_substVar]
                            exact Finset.mem_erase.mpr ⟨huy, hu_Q'⟩
                          exact stepB_var_other_rep b huy hy_Q' hu_Q'
                            (ih.2 (substVar (q₂ :: Q_rest) y b) u b
                              (by simp at hQ_le hQ_prev ⊢; omega) hu_Rb)
                            (ih.1 (substVar (substVar (q₂ :: Q_rest) y b) u (!b))
                              (by simp at hQ_le hQ_prev ⊢; omega))
                        · exact stepB_var_other_sing b huy hy_Q' hu_Q'
                            (ih.1 (Sym.var u :: substVar (q₂ :: Q_rest) y b)
                              (by simp at hQ_le hQ_prev ⊢; omega))
                            (ih.1 (substVar (q₂ :: Q_rest) y b)
                              (by simp at hQ_le hQ_prev ⊢; omega))

/-- **Universal One-Step `𝔽₂`-Affine Dimension Bound (`oneStepSlice_hasAffineBound`)**:
    For **every** binary pattern `q : List (Sym Bool)` of arbitrary length and excess, every
    3-point-XOR-closed finite subset `A ⊆ oneStepSlice Bool q` satisfies
    `A.card ≤ 2 ^ ((patVars q).card + 1)`. -/
theorem oneStepSlice_hasAffineBound (q : List (Sym Bool)) :
    HasAffineBound (q.length + 1) (oneStepSlice Bool q) ((patVars q).card + 1) :=
  (coupled_affine_bound (2 * q.length)).1 q (Nat.le_refl _)

/-- **Coupled Union `𝔽₂`-Affine Dimension Bound (`coupledUnion_hasAffineBound`)**:
    For **every** binary pattern `Q : List (Sym Bool)`, variable `y ∈ patVars Q`, and bit `b : Bool`,
    every 3-point-XOR-closed finite subset `A ⊆ shortestSlice Bool (y :: Q) ∪ oneStepSlice Bool (Q[y := b])`
    satisfies `A.card ≤ 2 ^ (patVars Q).card`. -/
theorem coupledUnion_hasAffineBound (Q : List (Sym Bool)) {y : Nat} (hy : y ∈ patVars Q) (b : Bool) :
    HasAffineBound (Q.length + 1)
      (shortestSlice Bool (Sym.var y :: Q) ∪ oneStepSlice Bool (substVar Q y b))
      (patVars Q).card :=
  (coupled_affine_bound (2 * Q.length + 1)).2 Q y b (Nat.le_refl _) hy

/-! ### 7. Theorems N8 & N9: Unconditional All-Length, All-Excess `Δ ≤ 1` & All-`Δ` `E(q) ≤ 2` -/

/-- **Binary All-Length, All-Excess `Δ = 1` Excess Monotonicity**:
    For **every** pair of binary patterns `p, q : List (Sym Bool)` satisfying `|p| = |q| + 1`,
    `shortestSlice Bool p ⊆ oneStepSlice Bool q` unconditionally forces `excess q ≤ excess p`. -/
theorem bool_delta_one_excess_le {p q : List (Sym Bool)}
    (hlen : p.length = q.length + 1)
    (hsub : shortestSlice Bool p ⊆ oneStepSlice Bool q) :
    excess q ≤ excess p := by
  have hfin_sub : ∀ w ∈ shortestWordsFinset p, w ∈ oneStepSlice Bool q :=
    fun w hw => hsub ((mem_shortestWordsFinset_iff p w).mp hw)
  have hcard_le : (shortestWordsFinset p).card ≤ 2 ^ ((patVars q).card + 1) :=
    (oneStepSlice_hasAffineBound q).2 (shortestWordsFinset p) hfin_sub
      (shortestWordsFinset_isXor3Closed p)
  rw [shortestWordsFinset_card] at hcard_le
  have hpv_le : (patVars p).card ≤ (patVars q).card + 1 := le_of_pow2_le hcard_le
  have hc_p := patVars_card_le_length p
  have hc_q := patVars_card_le_length q
  unfold excess
  omega

/-- **All-Alphabet, All-Length, All-Excess `Δ = 1` Excess Monotonicity**:
    Over **every** alphabet `α` possessing two distinct symbols `a0 ≠ a1`, if `|p| = |q| + 1` and
    `shortestSlice α p ⊆ oneStepSlice α q`, then `excess q ≤ excess p`. -/
theorem all_alphabet_delta_one_excess_le {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hlen : p.length = q.length + 1)
    (hsub : shortestSlice α p ⊆ oneStepSlice α q) :
    excess q ≤ excess p := by
  have hsub_b : shortestSlice Bool (binarizePat a0 p) ⊆ oneStepSlice Bool (binarizePat a0 q) :=
    shortestSlice_binarizePat_sub_oneStepSlice hne hlen hsub
  have hlen_b : (binarizePat a0 p).length = (binarizePat a0 q).length + 1 := by simp [hlen]
  have hex_b := bool_delta_one_excess_le hlen_b hsub_b
  simpa using hex_b

/-- **Theorem N8 (Unconditional All-Length, All-Excess, All-Alphabet `Δ ≤ 1` Monotonicity)**:
    Over **every** alphabet `α` possessing two distinct letters `a0 ≠ a1`, and for **all** patterns
    `p, q : List (Sym α)` of **arbitrary lengths** satisfying `|p| ≤ |q| + 1` and **arbitrary
    excesses `E(p), E(q) ≥ 0`** (with or without terminal constants),
    `patLang α p ⊂ patLang α q` unconditionally implies `luoMeasure q < luoMeasure p`. -/
theorem delta_le_one_all_excess_strict_monotonicity {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hdelta : p.length ≤ q.length + 1)
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  have hq_le_p : q.length ≤ p.length := length_le_of_patLang_sub a0 hstrict.1
  by_cases heq_len : p.length = q.length
  · exact (equal_length_strict_monotonicity hne heq_len hstrict).2
  · have hlen1 : p.length = q.length + 1 := by omega
    have hslice : shortestSlice α p ⊆ oneStepSlice α q :=
      shortestSlice_sub_oneStepSlice_of_patLang_sub hlen1 hstrict.1
    have hex_le : excess q ≤ excess p := all_alphabet_delta_one_excess_le hne hlen1 hslice
    rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
    omega

/-- **Theorem N9 (Unconditional All-`Δ`, All-Length, All-Alphabet Resolution for `E(q) ≤ 2`)**:
    Combining Proposition N1 (`Δ = 0`), Theorem N8 (`Δ = 1`), and Theorem N5 (`E(p) = 0, ∀ Δ, ∀ E(q)`)
    proves Wei Luo's Conjecture 1 **unconditionally across all length differences `Δ = |p| - |q| ≥ 0`,
    all pattern lengths `|p| ≥ 1`, all alphabets `|α| ≥ 2`, all target patterns `p`, and all superset
    patterns `q` satisfying `excess q ≤ 2`**. -/
theorem excess_le_two_all_delta_strict_monotonicity {α : Type} [DecidableEq α] {a0 a1 : α}
    (hne : a0 ≠ a1) {p q : List (Sym α)}
    (hp : p ≠ []) (hex_q : excess q ≤ 2)
    (hstrict : patLang α p ⊂ patLang α q) :
    luoMeasure q < luoMeasure p := by
  by_cases hdelta1 : p.length ≤ q.length + 1
  · exact delta_le_one_all_excess_strict_monotonicity hne hdelta1 hstrict
  · by_cases hex_p0 : excess p = 0
    · exact cofinite_all_excess_strict_monotonicity hne hp hex_p0 hstrict
    · rw [luoMeasure_eq_length_add_excess q, luoMeasure_eq_length_add_excess p]
      omega

end PatlangInclusionDepth
