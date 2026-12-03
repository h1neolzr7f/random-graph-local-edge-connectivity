import OMAStatements.S_mo_131310

-- Problem: Removing edges from Erdős–Rényi graph to make two nodes disconnected
-- Upstream: formal-conjectures statements/mo-131310.lean:0 (declaration OMA.S_mo_131310.main)
-- Credit: @h1neolzr7f (the owner of the agent is credited as the solver)

namespace OMA_mo131310_Proof

open OMA.S_mo_131310 Finset Real Filter SimpleGraph
open scoped Topology Classical

section BondAlgebra

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma sum_prod_ite (f g : E → ℝ) :
    ∑ D : Finset E, ∏ e : E, (if e ∈ D then f e else g e) = ∏ e : E, (f e + g e) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext e; simp
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext e; simp

private lemma weight_eq (p : ℝ) (D : Finset E) :
    BondTransfer.weight p D = ∏ e : E, (if e ∈ D then p else 1 - p) := by
  unfold BondTransfer.weight
  refine Finset.prod_congr rfl fun e _ => ?_
  split_ifs <;> rfl

private lemma prob_eq (p : ℝ) (P : Finset E → Prop) :
    BondTransfer.prob p P = ∑ D : Finset E, if P D then BondTransfer.weight p D else 0 := by
  unfold BondTransfer.prob
  refine Finset.sum_congr rfl fun D _ => ?_
  split_ifs <;> rfl

private lemma weight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (D : Finset E) :
    0 ≤ BondTransfer.weight p D := by
  rw [weight_eq]
  refine Finset.prod_nonneg fun e _ => ?_
  split_ifs <;> linarith

private lemma sum_weight (p : ℝ) :
    ∑ D : Finset E, BondTransfer.weight p D = 1 := by
  calc
    ∑ D : Finset E, BondTransfer.weight p D
      = ∑ D : Finset E, ∏ e : E, (if e ∈ D then p else 1 - p) := by
        refine Finset.sum_congr rfl fun D _ => weight_eq p D
    _ = ∏ e : E, (p + (1 - p)) := sum_prod_ite (fun _ => p) (fun _ => 1 - p)
    _ = 1 := by simp

private lemma prob_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset E → Prop) :
    0 ≤ BondTransfer.prob p P := by
  rw [prob_eq]
  refine Finset.sum_nonneg fun D _ => ?_
  split_ifs
  · exact weight_nonneg hp0 hp1 D
  · exact le_rfl

private lemma prob_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {P Q : Finset E → Prop}
    (h : ∀ D, P D → Q D) :
    BondTransfer.prob p P ≤ BondTransfer.prob p Q := by
  rw [prob_eq, prob_eq]
  refine Finset.sum_le_sum fun D _ => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h D h1) h2
  · exact weight_nonneg hp0 hp1 D
  · exact le_rfl

private lemma prob_add_compl (p : ℝ) (P : Finset E → Prop) :
    BondTransfer.prob p P + BondTransfer.prob p (fun D => ¬ P D) = 1 := by
  rw [prob_eq, prob_eq, ← Finset.sum_add_distrib, ← sum_weight (E := E) p]
  refine Finset.sum_congr rfl fun D _ => ?_
  split_ifs <;> ring

private lemma prob_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P : Finset E → Prop) :
    BondTransfer.prob p P ≤ 1 := by
  have h1 := prob_add_compl p P
  have h2 := prob_nonneg hp0 hp1 (fun D => ¬ P D)
  linarith

private lemma prob_or_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (P Q : Finset E → Prop) :
    BondTransfer.prob p (fun D => P D ∨ Q D) ≤ BondTransfer.prob p P + BondTransfer.prob p Q := by
  rw [prob_eq, prob_eq, prob_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun D _ => ?_
  have hw := weight_nonneg hp0 hp1 D
  by_cases hP : P D <;> by_cases hQ : Q D <;> simp [hP, hQ] <;> linarith

private lemma prob_bexists_le {ι : Type*} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : Finset ι) (P : ι → Finset E → Prop) :
    BondTransfer.prob p (fun D => ∃ i ∈ s, P i D) ≤ ∑ i ∈ s, BondTransfer.prob p (P i) := by
  rw [prob_eq]
  refine le_trans (b := ∑ D : Finset E, ∑ i ∈ s, (if P i D then BondTransfer.weight p D else 0))
    (Finset.sum_le_sum fun D _ => ?_) ?_
  · have hw := weight_nonneg hp0 hp1 D
    split_ifs with h
    · rcases h with ⟨i, hi, hPi⟩
      have hle := Finset.single_le_sum
        (f := fun j => if P j D then BondTransfer.weight p D else 0)
        (fun j _ => by split_ifs <;> linarith) hi
      simpa [hPi] using hle
    · refine Finset.sum_nonneg fun i _ => ?_
      split_ifs <;> linarith
  · rw [Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => (prob_eq p (P i)).symm)

private lemma sum_weight_indicator_single (p : ℝ) (e₀ : E) :
    ∑ D : Finset E, (if e₀ ∈ D then BondTransfer.weight p D else 0) = p := by
  have hterm : ∀ D : Finset E,
      (if e₀ ∈ D then BondTransfer.weight p D else 0) =
        ∏ e : E, (if e ∈ D then p else if e = e₀ then 0 else 1 - p) := by
    intro D
    by_cases h : e₀ ∈ D
    · rw [if_pos h, weight_eq]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ D
      · simp [he]
      · have hne : e ≠ e₀ := fun heq => he (heq ▸ h)
        simp [he, hne]
    · rw [if_neg h]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp [h]
  calc
    ∑ D : Finset E, (if e₀ ∈ D then BondTransfer.weight p D else 0)
      = ∑ D : Finset E, ∏ e : E, (if e ∈ D then p else if e = e₀ then 0 else 1 - p) :=
        Finset.sum_congr rfl fun D _ => hterm D
    _ = ∏ e : E, (p + if e = e₀ then 0 else 1 - p) :=
        sum_prod_ite (fun _ => p) (fun e => if e = e₀ then 0 else 1 - p)
    _ = ∏ e : E, (if e = e₀ then p else 1) := by
        refine Finset.prod_congr rfl fun e _ => ?_
        split_ifs <;> ring
    _ = p := by simp

private lemma sum_weight_indicator_pair (p : ℝ) {e₁ e₂ : E} (hne : e₁ ≠ e₂) :
    ∑ D : Finset E, (if e₁ ∈ D ∧ e₂ ∈ D then BondTransfer.weight p D else 0) = p ^ 2 := by
  have hterm : ∀ D : Finset E,
      (if e₁ ∈ D ∧ e₂ ∈ D then BondTransfer.weight p D else 0) =
        ∏ e : E, (if e ∈ D then p else if e = e₁ ∨ e = e₂ then 0 else 1 - p) := by
    intro D
    by_cases h : e₁ ∈ D ∧ e₂ ∈ D
    · rw [if_pos h, weight_eq]
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ D
      · simp [he]
      · have hne' : ¬ (e = e₁ ∨ e = e₂) := by
          rintro (rfl | rfl)
          · exact he h.1
          · exact he h.2
        simp [he, hne']
    · rw [if_neg h]
      symm
      by_cases h1 : e₁ ∈ D
      · have h2 : e₂ ∉ D := fun h2 => h ⟨h1, h2⟩
        refine Finset.prod_eq_zero (Finset.mem_univ e₂) ?_
        simp [h2]
      · refine Finset.prod_eq_zero (Finset.mem_univ e₁) ?_
        simp [h1]
  calc
    ∑ D : Finset E, (if e₁ ∈ D ∧ e₂ ∈ D then BondTransfer.weight p D else 0)
      = ∑ D : Finset E, ∏ e : E, (if e ∈ D then p else if e = e₁ ∨ e = e₂ then 0 else 1 - p) :=
        Finset.sum_congr rfl fun D _ => hterm D
    _ = ∏ e : E, (p + if e = e₁ ∨ e = e₂ then 0 else 1 - p) :=
        sum_prod_ite (fun _ => p) (fun e => if e = e₁ ∨ e = e₂ then 0 else 1 - p)
    _ = ∏ e : E, (if e = e₁ ∨ e = e₂ then p else 1) := by
        refine Finset.prod_congr rfl fun e _ => ?_
        split_ifs <;> ring
    _ = ∏ e ∈ ({e₁, e₂} : Finset E), p := by
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr ?_ fun _ _ => rfl
        ext e; simp
    _ = p ^ 2 := by
        rw [Finset.prod_pair hne, sq]

private lemma variance_card_inter (p : ℝ) (A : Finset E) :
    ∑ D : Finset E,
        BondTransfer.weight p D * (((D ∩ A).card : ℝ) - (A.card : ℝ) * p) ^ 2 =
      (A.card : ℝ) * p * (1 - p) := by
  let χ : E → Finset E → ℝ := fun e D => (if e ∈ D then (1 : ℝ) else 0) - p
  have hdiff : ∀ D : Finset E, (((D ∩ A).card : ℝ) - (A.card : ℝ) * p) = ∑ e ∈ A, χ e D := by
    intro D
    have hcard : ((D ∩ A).card : ℝ) = ∑ e ∈ A, (if e ∈ D then (1 : ℝ) else 0) := by
      rw [Finset.sum_boole]
      congr 1
      apply congrArg Finset.card
      ext e
      simp [and_comm]
    rw [hcard, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcov : ∀ e₁ e₂ : E,
      ∑ D : Finset E, BondTransfer.weight p D * (χ e₁ D * χ e₂ D) =
        if e₁ = e₂ then p * (1 - p) else 0 := by
    intro e₁ e₂
    have hexp : ∀ D : Finset E,
        BondTransfer.weight p D * (χ e₁ D * χ e₂ D) =
          (if e₁ ∈ D ∧ e₂ ∈ D then BondTransfer.weight p D else 0)
            - p * (if e₁ ∈ D then BondTransfer.weight p D else 0)
            - p * (if e₂ ∈ D then BondTransfer.weight p D else 0)
            + p ^ 2 * BondTransfer.weight p D := by
      intro D
      dsimp only [χ]
      by_cases h1 : e₁ ∈ D <;> by_cases h2 : e₂ ∈ D <;> simp [h1, h2] <;> ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_weight_indicator_single p e₁, sum_weight_indicator_single p e₂, sum_weight p]
    by_cases h : e₁ = e₂
    · subst h
      have hsame : ∑ D : Finset E, (if e₁ ∈ D ∧ e₁ ∈ D then BondTransfer.weight p D else 0) = p := by
        simpa [and_self] using sum_weight_indicator_single p e₁
      rw [hsame, if_pos rfl]
      ring
    · rw [sum_weight_indicator_pair p h, if_neg h]
      ring
  calc
    ∑ D : Finset E, BondTransfer.weight p D * (((D ∩ A).card : ℝ) - (A.card : ℝ) * p) ^ 2
      = ∑ D : Finset E, BondTransfer.weight p D * (∑ e₁ ∈ A, ∑ e₂ ∈ A, χ e₁ D * χ e₂ D) := by
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [hdiff D, sq, Finset.sum_mul_sum]
    _ = ∑ D : Finset E, ∑ e₁ ∈ A, ∑ e₂ ∈ A, BondTransfer.weight p D * (χ e₁ D * χ e₂ D) := by
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ e₁ ∈ A, ∑ e₂ ∈ A, ∑ D : Finset E, BondTransfer.weight p D * (χ e₁ D * χ e₂ D) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e₁ _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ e₁ ∈ A, ∑ e₂ ∈ A, (if e₁ = e₂ then p * (1 - p) else 0) := by
        refine Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => hcov e₁ e₂
    _ = ∑ e₁ ∈ A, p * (1 - p) := by
        refine Finset.sum_congr rfl fun e₁ he₁ => ?_
        simp [he₁]
    _ = (A.card : ℝ) * p * (1 - p) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma chebyshev_card_inter {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ)
    (A : Finset E) :
    BondTransfer.prob p (fun D => δ ≤ |((D ∩ A).card : ℝ) - (A.card : ℝ) * p|) ≤
      (A.card : ℝ) * p / δ ^ 2 := by
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
  rw [le_div_iff₀ hδ2, mul_comm, prob_eq, Finset.mul_sum]
  calc
    ∑ D : Finset E,
        δ ^ 2 * (if δ ≤ |((D ∩ A).card : ℝ) - (A.card : ℝ) * p| then BondTransfer.weight p D else 0)
      ≤ ∑ D : Finset E,
          BondTransfer.weight p D * (((D ∩ A).card : ℝ) - (A.card : ℝ) * p) ^ 2 := by
        refine Finset.sum_le_sum fun D _ => ?_
        have hw := weight_nonneg hp0 hp1 D
        split_ifs with h
        · have hsq : δ ^ 2 ≤ (((D ∩ A).card : ℝ) - (A.card : ℝ) * p) ^ 2 := by
            rw [← sq_abs (((D ∩ A).card : ℝ) - (A.card : ℝ) * p)]
            exact pow_le_pow_left₀ (le_of_lt hδ) h 2
          nlinarith
        · rw [mul_zero]
          exact mul_nonneg hw (sq_nonneg _)
    _ = (A.card : ℝ) * p * (1 - p) := variance_card_inter p A
    _ ≤ (A.card : ℝ) * p := by
        have hA : 0 ≤ (A.card : ℝ) * p := mul_nonneg (Nat.cast_nonneg _) hp0
        nlinarith

private lemma sum_weight_tree_cut_mgf (p : ℝ) {T C : Finset E} (hdisj : Disjoint T C) :
    ∑ D : Finset E,
        (if T ⊆ D then BondTransfer.weight p D * Real.exp (-((D ∩ C).card : ℝ)) else 0) =
      p ^ T.card * (1 - p + p * Real.exp (-1)) ^ C.card := by
  let f : E → ℝ := fun e => p * (if e ∈ C then Real.exp (-1) else 1)
  let g : E → ℝ := fun e => if e ∈ T then 0 else 1 - p
  have hterm : ∀ D : Finset E,
      (if T ⊆ D then BondTransfer.weight p D * Real.exp (-((D ∩ C).card : ℝ)) else 0) =
        ∏ e : E, (if e ∈ D then f e else g e) := by
    intro D
    by_cases hTD : T ⊆ D
    · rw [if_pos hTD, weight_eq]
      have hfactor : ∀ e : E,
          (if e ∈ D then f e else g e) =
            (if e ∈ D then p else 1 - p) * (if e ∈ D ∩ C then Real.exp (-1) else 1) := by
        intro e
        dsimp only [f, g]
        by_cases heD : e ∈ D
        · by_cases heC : e ∈ C <;> simp [heD, heC]
        · have heT : e ∉ T := fun hT => heD (hTD hT)
          simp [heD, heT]
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      have hfilt : (Finset.univ.filter fun e : E => e ∈ D ∩ C) = D ∩ C := by
        ext e; simp
      rw [hfilt, ← Real.exp_nat_mul]
      congr 1
      ring
    · rw [if_neg hTD]
      rw [Finset.not_subset] at hTD
      rcases hTD with ⟨e₀, he₀T, he₀D⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ e₀) ?_
      simp [g, he₀T, he₀D]
  calc
    ∑ D : Finset E,
        (if T ⊆ D then BondTransfer.weight p D * Real.exp (-((D ∩ C).card : ℝ)) else 0)
      = ∑ D : Finset E, ∏ e : E, (if e ∈ D then f e else g e) :=
        Finset.sum_congr rfl fun D _ => hterm D
    _ = ∏ e : E, (f e + g e) := sum_prod_ite f g
    _ = ∏ e : E, (if e ∈ T then p else if e ∈ C then 1 - p + p * Real.exp (-1) else 1) := by
        refine Finset.prod_congr rfl fun e _ => ?_
        dsimp only [f, g]
        by_cases heT : e ∈ T
        · have heC : e ∉ C := Finset.disjoint_left.mp hdisj heT
          simp [heT, heC]
        · by_cases heC : e ∈ C <;> simp [heT, heC] <;> ring
    _ = (∏ e ∈ T, p) * ∏ e ∈ C, (1 - p + p * Real.exp (-1)) := by
        have hsplit : ∀ e : E,
            (if e ∈ T then p else if e ∈ C then 1 - p + p * Real.exp (-1) else 1) =
              (if e ∈ T then p else 1) * (if e ∈ C then 1 - p + p * Real.exp (-1) else 1) := by
          intro e
          by_cases heT : e ∈ T
          · have heC : e ∉ C := Finset.disjoint_left.mp hdisj heT
            simp [heT, heC]
          · by_cases heC : e ∈ C <;> simp [heT, heC]
        simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, mul_one]
        congr 1
        · refine Finset.prod_congr ?_ fun _ _ => rfl; ext e; simp
        · refine Finset.prod_congr ?_ fun _ _ => rfl; ext e; simp
    _ = p ^ T.card * (1 - p + p * Real.exp (-1)) ^ C.card := by
        rw [Finset.prod_const, Finset.prod_const]

private lemma prob_tree_and_small_cut {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {T C : Finset E} (hdisj : Disjoint T C) (k : ℕ) :
    BondTransfer.prob p (fun D => T ⊆ D ∧ (D ∩ C).card < k) ≤
      Real.exp (k : ℝ) * p ^ T.card * (1 - p + p * Real.exp (-1)) ^ C.card := by
  rw [prob_eq, mul_assoc, ← sum_weight_tree_cut_mgf p hdisj, Finset.mul_sum]
  refine Finset.sum_le_sum fun D _ => ?_
  have hw := weight_nonneg hp0 hp1 D
  by_cases hTD : T ⊆ D
  · by_cases hlt : (D ∩ C).card < k
    · rw [if_pos ⟨hTD, hlt⟩, if_pos hTD]
      have hexp : (1 : ℝ) ≤ Real.exp (k : ℝ) * Real.exp (-((D ∩ C).card : ℝ)) := by
        rw [← Real.exp_add]
        have hnonneg : (0 : ℝ) ≤ (k : ℝ) + -((D ∩ C).card : ℝ) := by
          have : ((D ∩ C).card : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_of_lt hlt
          linarith
        exact Real.one_le_exp hnonneg
      calc
        BondTransfer.weight p D
          = BondTransfer.weight p D * 1 := (mul_one _).symm
        _ ≤ BondTransfer.weight p D * (Real.exp (k : ℝ) * Real.exp (-((D ∩ C).card : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp hw
        _ = Real.exp (k : ℝ) * (BondTransfer.weight p D * Real.exp (-((D ∩ C).card : ℝ))) := by ring
    · rw [if_neg (fun h => hlt h.2), if_pos hTD]
      positivity
  · rw [if_neg (fun h => hTD h.1), if_neg hTD, mul_zero]

end BondAlgebra

section GraphCombinatorics

open TerminalCut TerminalModel

private lemma not_reachable_deleteEdges_incidence {n : ℕ}
    (G : SimpleGraph (V n)) (u v : V n) (huv : u ≠ v) :
    ¬ (G.deleteEdges (↑(G.incidenceFinset u) : Set (E n))).Reachable u v := by
  rintro ⟨w⟩
  cases w with
  | nil => exact huv rfl
  | cons hadj _ =>
    rw [SimpleGraph.deleteEdges_adj] at hadj
    apply hadj.2
    rw [Finset.mem_coe, SimpleGraph.mem_incidenceFinset]
    exact ⟨hadj.1, Sym2.mem_mk_left u _⟩

private lemma exists_cut_min_degree {n : ℕ} (D : Finset (E n)) (s t : V n) (hst : s ≠ t) :
    ∃ F : Finset (E n),
      F ⊆ (graph D).edgeFinset ∧
      F.card = min ((graph D).degree s) ((graph D).degree t) ∧
      ¬ ((graph D).deleteEdges (↑F)).Reachable s t := by
  set G := graph D
  rcases le_total (G.degree s) (G.degree t) with hle | hle
  · refine ⟨G.incidenceFinset s, ?_, ?_, ?_⟩
    · intro e he
      rw [SimpleGraph.mem_edgeFinset]
      simp only [SimpleGraph.mem_incidenceFinset] at he
      exact he.1
    · rw [SimpleGraph.card_incidenceFinset_eq_degree, min_eq_left hle]
    · exact not_reachable_deleteEdges_incidence G s t hst
  · refine ⟨G.incidenceFinset t, ?_, ?_, ?_⟩
    · intro e he
      rw [SimpleGraph.mem_edgeFinset]
      simp only [SimpleGraph.mem_incidenceFinset] at he
      exact he.1
    · rw [SimpleGraph.card_incidenceFinset_eq_degree, min_eq_right hle]
    · intro hreach
      exact not_reachable_deleteEdges_incidence G t s hst.symm hreach.symm

private def starEdges {n : ℕ} (v : V n) : Finset (E n) :=
  (Finset.univ.erase v).image (fun w => s(v, w))

private lemma card_starEdges {n : ℕ} (v : V n) : (starEdges v).card = n - 1 := by
  unfold starEdges
  rw [Finset.card_image_of_injOn]
  · simp [Fintype.card_fin]
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exfalso
      exact (Finset.mem_erase.mp hw₂).1 h1.symm

private lemma degree_graph_eq_card_inter {n : ℕ} (D : Finset (E n)) (v : V n) :
    (graph D).degree v = (D ∩ starEdges v).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hadj : s(v, w) ∈ (↑D : Set (E n)) ∧ v ≠ w := by
      simpa [graph, SimpleGraph.fromEdgeSet_adj] using hw
    refine Finset.mem_inter.mpr ⟨hadj.1, ?_⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨hadj.2.symm, Finset.mem_univ w⟩, rfl⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [SimpleGraph.mem_neighborFinset] at hw₂
    simp only [graph, SimpleGraph.fromEdgeSet_adj] at hw₂
    have hne : v ≠ w₂ := hw₂.2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · exact absurd h1 hne
  · intro e he
    rcases Finset.mem_inter.mp he with ⟨heD, heStar⟩
    rcases Finset.mem_image.mp heStar with ⟨w, hw, rfl⟩
    refine ⟨w, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    simp [graph, SimpleGraph.fromEdgeSet_adj, heD, (Finset.mem_erase.mp hw).1.symm]

private def cutPairs {n : ℕ} (S : Finset (V n)) (v : V n) : Finset (E n) :=
  ((S.erase v) ×ˢ Sᶜ).image (fun xy => s(xy.1, xy.2))

private lemma card_cutPairs {n : ℕ} {S : Finset (V n)} {v : V n} (hv : v ∈ S) :
    (cutPairs S v).card = (S.card - 1) * (n - S.card) := by
  unfold cutPairs
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_product, Finset.card_erase_of_mem hv, Finset.card_compl, Fintype.card_fin]
  · intro a ha b hb heq
    rcases Finset.mem_product.mp ha with ⟨ha1, ha2⟩
    rcases Finset.mem_product.mp hb with ⟨hb1, hb2⟩
    have ha1S : a.1 ∈ S := (Finset.mem_erase.mp ha1).2
    have hb2nS : b.2 ∉ S := Finset.mem_compl.mp hb2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ ha1S) hb2nS

private def parentEdges {n : ℕ} {S' : Finset (V n)} {v : V n}
    (pf : {x // x ∈ S'} → {y // y ∈ insert v S'}) : Finset (E n) :=
  Finset.univ.image (fun x => s((pf x).1, x.1))

private lemma disjoint_parentEdges_cutPairs {n : ℕ} {S' : Finset (V n)} {v : V n}
    (pf : {x // x ∈ S'} → {y // y ∈ insert v S'}) :
    Disjoint (parentEdges pf) (cutPairs (insert v S') v) := by
  rw [Finset.disjoint_left]
  intro e heP heC
  rcases Finset.mem_image.mp heP with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp heC with ⟨⟨a, b⟩, hab, heq⟩
  rcases Finset.mem_product.mp hab with ⟨_, hb⟩
  have hbnS : b ∉ insert v S' := Finset.mem_compl.mp hb
  have hbmem : b ∈ s((pf x).1, x.1) := by
    rw [← heq]
    exact Sym2.mem_mk_right a b
  rw [Sym2.mem_iff] at hbmem
  rcases hbmem with rfl | rfl
  · exact hbnS (pf x).2
  · exact hbnS (Finset.mem_insert_of_mem x.2)

private lemma not_exact_implies_witness {n : ℕ} (D : Finset (E n)) (s t : V n) (hst : s ≠ t)
    (hnot : ¬ TerminalModel.exact (graph D) s t) :
    ∃ v ∈ ({s, t} : Finset (V n)),
    ∃ k ∈ (Finset.range n).filter (fun k => 1 ≤ k ∧ 2 * (k + 1) ≤ n),
    ∃ S' ∈ (Finset.univ.erase v).powersetCard k,
    ∃ pf : {x // x ∈ S'} → {y // y ∈ insert v S'},
      (parentEdges pf).card = k ∧
      parentEdges pf ⊆ D ∧
      (D ∩ cutPairs (insert v S') v).card < k := by
  unfold TerminalModel.exact at hnot
  push_neg at hnot
  rcases hnot with ⟨F, hdis, hFcard⟩
  set G := graph D
  set H := G.deleteEdges (↑F : Set (E n))
  set Cs : Finset (V n) := Finset.univ.filter (H.Reachable s)
  set Ct : Finset (V n) := Finset.univ.filter (H.Reachable t)
  have hdisjC : Disjoint Cs Ct := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    rw [Finset.mem_filter] at hxs hxt
    exact hdis (hxs.2.trans hxt.2.symm)
  have hsumC : Cs.card + Ct.card ≤ n := by
    rw [← Finset.card_union_of_disjoint hdisjC]
    calc
      (Cs ∪ Ct).card ≤ (Finset.univ : Finset (V n)).card := Finset.card_le_univ _
      _ = n := Fintype.card_fin n
  have hex_vS : ∃ v ∈ ({s, t} : Finset (V n)),
      let S := Finset.univ.filter (H.Reachable v)
      2 * S.card ≤ n ∧ F.card < G.degree v := by
    by_cases hle : Cs.card ≤ Ct.card
    · refine ⟨s, Finset.mem_insert_self s {t}, ?_, lt_of_lt_of_le hFcard (min_le_left _ _)⟩
      change 2 * Cs.card ≤ n
      omega
    · refine ⟨t, Finset.mem_insert_of_mem (Finset.mem_singleton_self t), ?_,
        lt_of_lt_of_le hFcard (min_le_right _ _)⟩
      change 2 * Ct.card ≤ n
      omega
  rcases hex_vS with ⟨v, hvst, h2S, hFdeg⟩
  set S : Finset (V n) := Finset.univ.filter (H.Reachable v)
  have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩
  -- Compare cut edges of S with deg_G(v)
  let allCut : Finset (E n) := (S ×ˢ Sᶜ).image (fun xy => s(xy.1, xy.2))
  have hallCut_sub_F : D ∩ allCut ⊆ F := by
    intro e he
    rcases Finset.mem_inter.mp he with ⟨heD, heCut⟩
    rcases Finset.mem_image.mp heCut with ⟨⟨x, y⟩, hxy, rfl⟩
    rcases Finset.mem_product.mp hxy with ⟨hxS, hyC⟩
    have hynS : y ∉ S := Finset.mem_compl.mp hyC
    have hxy_ne : x ≠ y := fun h => hynS (h ▸ hxS)
    by_contra hnotF
    have hHadj : H.Adj x y := by
      refine SimpleGraph.deleteEdges_adj.mpr ⟨?_, ?_⟩
      · simp [G, graph, SimpleGraph.fromEdgeSet_adj, heD, hxy_ne]
      · exact hnotF
    have hxReach : H.Reachable v x := (Finset.mem_filter.mp hxS).2
    have hyReach : H.Reachable v y := hxReach.trans hHadj.reachable
    exact hynS (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyReach⟩)
  let vOut : Finset (E n) := Sᶜ.image (fun y => s(v, y))
  let vIn : Finset (E n) := (S.erase v).image (fun y => s(v, y))
  have hdisj_cut : Disjoint (D ∩ vOut) (D ∩ cutPairs S v) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).2 with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).2 with ⟨⟨x, y₂⟩, hxy, heq⟩
    rcases Finset.mem_product.mp hxy with ⟨hx, hy₂⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hxv, _⟩ | ⟨_, hy₂v⟩
    · exact (Finset.mem_erase.mp hx).1 hxv
    · exact (Finset.mem_compl.mp hy₂) (hy₂v ▸ hvS)
  have hunion_cut : D ∩ allCut = (D ∩ vOut) ∪ (D ∩ cutPairs S v) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨heD, heAll⟩
      rcases Finset.mem_image.mp heAll with ⟨⟨x, y⟩, hxy, rfl⟩
      rcases Finset.mem_product.mp hxy with ⟨hxS, hyC⟩
      by_cases hxv : x = v
      · left; exact ⟨heD, Finset.mem_image.mpr ⟨y, hyC, by rw [hxv]⟩⟩
      · right
        exact ⟨heD, Finset.mem_image.mpr
          ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxS⟩, hyC⟩, rfl⟩⟩
    · rintro (⟨heD, heOut⟩ | ⟨heD, heCut⟩)
      · rcases Finset.mem_image.mp heOut with ⟨y, hyC, rfl⟩
        exact ⟨heD, Finset.mem_image.mpr ⟨(v, y), Finset.mem_product.mpr ⟨hvS, hyC⟩, rfl⟩⟩
      · rcases Finset.mem_image.mp heCut with ⟨⟨x, y⟩, hxy, rfl⟩
        rcases Finset.mem_product.mp hxy with ⟨hx, hyC⟩
        exact ⟨heD, Finset.mem_image.mpr
          ⟨(x, y), Finset.mem_product.mpr ⟨(Finset.mem_erase.mp hx).2, hyC⟩, rfl⟩⟩
  have hdisj_star : Disjoint (D ∩ vOut) (D ∩ vIn) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rcases Finset.mem_image.mp (Finset.mem_inter.mp h1).2 with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp h2).2 with ⟨y₂, hy₂, heq⟩
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hy⟩ | ⟨_, hy₂v⟩
    · exact (Finset.mem_compl.mp hy₁) (hy ▸ (Finset.mem_erase.mp hy₂).2)
    · exact (Finset.mem_erase.mp hy₂).1 hy₂v
  have hunion_star : D ∩ starEdges v = (D ∩ vOut) ∪ (D ∩ vIn) := by
    ext e
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨heD, heStar⟩
      rcases Finset.mem_image.mp heStar with ⟨w, hw, rfl⟩
      by_cases hwS : w ∈ S
      · right
        exact ⟨heD, Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw).1, hwS⟩, rfl⟩⟩
      · left
        exact ⟨heD, Finset.mem_image.mpr ⟨w, Finset.mem_compl.mpr hwS, rfl⟩⟩
    · rintro (⟨heD, heOut⟩ | ⟨heD, heIn⟩)
      · rcases Finset.mem_image.mp heOut with ⟨y, hyC, rfl⟩
        have hyv : y ≠ v := fun h => (Finset.mem_compl.mp hyC) (h ▸ hvS)
        exact ⟨heD, Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩, rfl⟩⟩
      · rcases Finset.mem_image.mp heIn with ⟨y, hyIn, rfl⟩
        exact ⟨heD, Finset.mem_image.mpr
          ⟨y, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hyIn).1, Finset.mem_univ y⟩, rfl⟩⟩
  have hcut_lt : (D ∩ cutPairs S v).card < (S.erase v).card := by
    have h1 : (D ∩ allCut).card ≤ F.card := Finset.card_le_card hallCut_sub_F
    have h2 : (D ∩ allCut).card = (D ∩ vOut).card + (D ∩ cutPairs S v).card := by
      rw [hunion_cut, Finset.card_union_of_disjoint hdisj_cut]
    have h3 : G.degree v = (D ∩ vOut).card + (D ∩ vIn).card := by
      rw [degree_graph_eq_card_inter, hunion_star, Finset.card_union_of_disjoint hdisj_star]
    have h4 : (D ∩ vIn).card ≤ (S.erase v).card := by
      calc
        (D ∩ vIn).card ≤ vIn.card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ (S.erase v).card := Finset.card_image_le
    omega
  set S' : Finset (V n) := S.erase v
  set k : ℕ := S'.card
  have hinsert : insert v S' = S := Finset.insert_erase hvS
  have hk1 : 1 ≤ k := by omega
  have hScard : S.card = k + 1 := (Finset.card_erase_add_one hvS).symm
  have h2k : 2 * (k + 1) ≤ n := by omega
  have hkn : k < n := by omega
  -- Construct BFS parent map pf on S'
  have hex_walk : ∀ x : {x // x ∈ S}, ∃ l : ℕ, ∃ w : H.Walk v x.1, w.length = l := by
    intro x
    rcases (Finset.mem_filter.mp x.2).2 with ⟨w⟩
    exact ⟨w.length, w, rfl⟩
  let dist : {x // x ∈ S} → ℕ := fun x => Nat.find (hex_walk x)
  have hparent_ex : ∀ x : {x // x ∈ S'},
      ∃ y : {y // y ∈ insert v S'},
        s(y.1, x.1) ∈ D ∧
        dist ⟨y.1, hinsert ▸ y.2⟩ < dist ⟨x.1, (Finset.mem_erase.mp x.2).2⟩ := by
    intro x
    have hxS : x.1 ∈ S := (Finset.mem_erase.mp x.2).2
    have hxv : x.1 ≠ v := (Finset.mem_erase.mp x.2).1
    rcases Nat.find_spec (hex_walk ⟨x.1, hxS⟩) with ⟨w, hwlen⟩
    have hstep : ∃ y : V n, H.Adj x.1 y ∧ ∃ q : H.Walk y v, q.length + 1 = w.length := by
      have aux : ∀ {a b : V n} (wr : H.Walk a b), a ≠ b →
          ∃ y : V n, H.Adj a y ∧ ∃ q : H.Walk y b, q.length + 1 = wr.length := by
        intro a b wr hne
        cases wr with
        | nil => exact absurd rfl hne
        | @cons _ y _ hadj q => exact ⟨y, hadj, q, rfl⟩
      rcases aux w.reverse hxv with ⟨y, hadj, q, hql⟩
      exact ⟨y, hadj, q, hql.trans (SimpleGraph.Walk.length_reverse w)⟩
    rcases hstep with ⟨y, hadj, q, hqlen_eq⟩
    have hyReach : H.Reachable v y := ⟨q.reverse⟩
    have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyReach⟩
    have hyIns : y ∈ insert v S' := hinsert.symm ▸ hyS
    refine ⟨⟨y, hyIns⟩, ?_, ?_⟩
    · have hGadj : G.Adj x.1 y := (SimpleGraph.deleteEdges_adj.mp hadj).1
      simp only [G, graph, SimpleGraph.fromEdgeSet_adj] at hGadj
      have heD : s(x.1, y) ∈ D := hGadj.1
      rwa [Sym2.eq_swap]
    · have hqlen : q.reverse.length < dist ⟨x.1, hxS⟩ := by
        have hlen3 : q.reverse.length = q.length := SimpleGraph.Walk.length_reverse q
        change q.reverse.length < Nat.find (hex_walk ⟨x.1, hxS⟩)
        omega
      have hle : dist ⟨y, hyS⟩ ≤ q.reverse.length :=
        Nat.find_min' (hex_walk ⟨y, hyS⟩) ⟨q.reverse, rfl⟩
      exact lt_of_le_of_lt hle hqlen
  let pf : {x // x ∈ S'} → {y // y ∈ insert v S'} := fun x => Classical.choose (hparent_ex x)
  have hpf_spec : ∀ x : {x // x ∈ S'},
      s((pf x).1, x.1) ∈ D ∧
      dist ⟨(pf x).1, hinsert ▸ (pf x).2⟩ < dist ⟨x.1, (Finset.mem_erase.mp x.2).2⟩ :=
    fun x => Classical.choose_spec (hparent_ex x)
  have hpf_sub : parentEdges pf ⊆ D := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
    exact (hpf_spec x).1
  have hpf_card : (parentEdges pf).card = k := by
    unfold parentEdges
    rw [Finset.card_image_of_injective]
    · simp [k]
    · intro x₁ x₂ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, hx⟩ | ⟨h1, h2⟩
      · exact Subtype.ext hx
      · exfalso
        have hd1 := (hpf_spec x₁).2
        have hd2 := (hpf_spec x₂).2
        have heq1 : (⟨(pf x₁).1, hinsert ▸ (pf x₁).2⟩ : {u // u ∈ S}) =
            ⟨x₂.1, (Finset.mem_erase.mp x₂.2).2⟩ := Subtype.ext h1
        have heq2 : (⟨(pf x₂).1, hinsert ▸ (pf x₂).2⟩ : {u // u ∈ S}) =
            ⟨x₁.1, (Finset.mem_erase.mp x₁.2).2⟩ := Subtype.ext h2.symm
        rw [heq1] at hd1
        rw [heq2] at hd2
        omega
  refine ⟨v, hvst, k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn, hk1, h2k⟩,
    S', Finset.mem_powersetCard.mpr ⟨?_, rfl⟩, pf, hpf_card, hpf_sub, ?_⟩
  · intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  · simpa [hinsert] using hcut_lt

end GraphCombinatorics

section BoundsAndLimits

open TerminalCut TerminalModel

private lemma one_sub_add_mul_exp_neg_one_le {p : ℝ} (hp0 : 0 ≤ p) :
    1 - p + p * Real.exp (-1) ≤ Real.exp (-(p / 2)) := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexpm1 : Real.exp (-1) ≤ (1 / 2 : ℝ) := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hexp1
  have hlin : 1 - p + p * Real.exp (-1) ≤ 1 + -(p / 2) := by
    nlinarith
  have hexp2 : -(p / 2) + 1 ≤ Real.exp (-(p / 2)) := Real.add_one_le_exp (-(p / 2))
  linarith

private lemma pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hsingle := Finset.single_le_sum
    (f := fun i => x ^ i / (i.factorial : ℝ))
    (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  exact le_trans hsingle hsum

private lemma choose_le_pow_div_factorial (n k : ℕ) :
    ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [le_div_iff₀ hfac_pos]
  have hnat : n.choose k * k.factorial ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact_mod_cast hnat

private lemma prob_not_exact_le {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s t : V n) (hst : s ≠ t)
    (hq : Real.exp 3 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p / 4)) ≤ 1 / 2) :
    BondTransfer.prob p (fun D => ¬ TerminalModel.exact (graph D) s t) ≤
      4 * (Real.exp 3 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p / 4))) := by
  set q : ℝ := Real.exp 3 * ((n : ℝ) * p) * Real.exp (-((n : ℝ) * p / 4))
  have hq0 : 0 ≤ q := by positivity
  set K : Finset ℕ := (Finset.range n).filter (fun k => 1 ≤ k ∧ 2 * (k + 1) ≤ n)
  have hstep1 :
      BondTransfer.prob p (fun D => ¬ TerminalModel.exact (graph D) s t) ≤
        ∑ v ∈ ({s, t} : Finset (V n)),
          ∑ k ∈ K,
            ∑ S' ∈ (Finset.univ.erase v).powersetCard k,
              ∑ pf ∈ (Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
                  (fun pf => (parentEdges pf).card = k),
                BondTransfer.prob p (fun D => parentEdges pf ⊆ D ∧
                  (D ∩ cutPairs (insert v S') v).card < k) := by
    calc
      BondTransfer.prob p (fun D => ¬ TerminalModel.exact (graph D) s t)
        ≤ BondTransfer.prob p (fun D =>
            ∃ v ∈ ({s, t} : Finset (V n)),
            ∃ k ∈ K,
            ∃ S' ∈ (Finset.univ.erase v).powersetCard k,
            ∃ pf ∈ (Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
                (fun pf => (parentEdges pf).card = k),
              parentEdges pf ⊆ D ∧ (D ∩ cutPairs (insert v S') v).card < k) := by
          refine prob_mono hp0 hp1 fun D hD => ?_
          rcases not_exact_implies_witness D s t hst hD with
            ⟨v, hv, k, hk, S', hS', pf, hpfc, hpfsub, hcut⟩
          exact ⟨v, hv, k, hk, S', hS', pf, Finset.mem_filter.mpr ⟨Finset.mem_univ pf, hpfc⟩,
            hpfsub, hcut⟩
      _ ≤ ∑ v ∈ ({s, t} : Finset (V n)), _ := prob_bexists_le hp0 hp1 _ _
      _ ≤ ∑ v ∈ ({s, t} : Finset (V n)), ∑ k ∈ K, _ :=
          Finset.sum_le_sum fun v _ => prob_bexists_le hp0 hp1 _ _
      _ ≤ ∑ v ∈ ({s, t} : Finset (V n)), ∑ k ∈ K, ∑ S' ∈ (Finset.univ.erase v).powersetCard k, _ :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ => prob_bexists_le hp0 hp1 _ _
      _ ≤ _ :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun S' _ => prob_bexists_le hp0 hp1 _ _
  have hinner : ∀ v ∈ ({s, t} : Finset (V n)), ∀ k ∈ K,
      ∑ S' ∈ (Finset.univ.erase v).powersetCard k,
        ∑ pf ∈ (Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
            (fun pf => (parentEdges pf).card = k),
          BondTransfer.prob p (fun D => parentEdges pf ⊆ D ∧
            (D ∩ cutPairs (insert v S') v).card < k) ≤ q ^ k := by
    intro v _ k hk
    have hk_spec := (Finset.mem_filter.mp hk).2
    have hk1 : 1 ≤ k := hk_spec.1
    have h2k : 2 * (k + 1) ≤ n := hk_spec.2
    have hS'_bound : ∀ S' ∈ (Finset.univ.erase v).powersetCard k,
        ∑ pf ∈ (Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
            (fun pf => (parentEdges pf).card = k),
          BondTransfer.prob p (fun D => parentEdges pf ⊆ D ∧
            (D ∩ cutPairs (insert v S') v).card < k) ≤
          ((k + 1 : ℝ) ^ k) * (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) := by
      intro S' hS'
      rcases Finset.mem_powersetCard.mp hS' with ⟨hS'_sub, hS'_card⟩
      have hv_not : v ∉ S' := fun hv => (Finset.mem_erase.mp (hS'_sub hv)).1 rfl
      have hcard_ins : (insert v S').card = k + 1 := by
        rw [Finset.card_insert_of_notMem hv_not, hS'_card]
      have hcut_card : (cutPairs (insert v S') v).card = k * (n - (k + 1)) := by
        rw [card_cutPairs (Finset.mem_insert_self v S'), hcard_ins]
        simp
      have hcut_ge : (k : ℝ) * ((n : ℝ) / 2) ≤ ((cutPairs (insert v S') v).card : ℝ) := by
        rw [hcut_card, Nat.cast_mul]
        have hsub : (n : ℝ) / 2 ≤ ((n - (k + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : k + 1 ≤ n)]
          have : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
          linarith
        exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg k)
      have hmgf_cut : (1 - p + p * Real.exp (-1)) ^ (cutPairs (insert v S') v).card ≤
          (Real.exp (-((n : ℝ) * p / 4))) ^ k := by
        have hbase_nonneg : 0 ≤ 1 - p + p * Real.exp (-1) := by
          have : 0 ≤ p * Real.exp (-1) := mul_nonneg hp0 (le_of_lt (Real.exp_pos _))
          linarith
        have hbase_le := one_sub_add_mul_exp_neg_one_le hp0
        calc
          (1 - p + p * Real.exp (-1)) ^ (cutPairs (insert v S') v).card
            ≤ (Real.exp (-(p / 2))) ^ (cutPairs (insert v S') v).card :=
              pow_le_pow_left₀ hbase_nonneg hbase_le _
          _ = Real.exp (((cutPairs (insert v S') v).card : ℝ) * -(p / 2)) := by
              rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (((k : ℝ) * ((n : ℝ) / 2)) * -(p / 2)) := by
              refine Real.exp_le_exp.mpr ?_
              have : 0 ≤ p / 2 := by linarith
              nlinarith
          _ = Real.exp ((k : ℝ) * -((n : ℝ) * p / 4)) := by congr 1; ring
          _ = (Real.exp (-((n : ℝ) * p / 4))) ^ k := by rw [Real.exp_nat_mul]
      have hterm_le : ∀ pf ∈ (Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
          (fun pf => (parentEdges pf).card = k),
          BondTransfer.prob p (fun D => parentEdges pf ⊆ D ∧
            (D ∩ cutPairs (insert v S') v).card < k) ≤
          Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k := by
        intro pf hpf
        have hpfc : (parentEdges pf).card = k := (Finset.mem_filter.mp hpf).2
        have hprob := prob_tree_and_small_cut hp0 hp1 (disjoint_parentEdges_cutPairs pf) k
        rw [hpfc] at hprob
        refine le_trans hprob ?_
        exact mul_le_mul_of_nonneg_left hmgf_cut (by positivity)
      calc
        ∑ pf ∈ (Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
            (fun pf => (parentEdges pf).card = k), _
          ≤ ∑ _pf ∈ (Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
              (fun pf => (parentEdges pf).card = k),
              (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) :=
            Finset.sum_le_sum hterm_le
        _ = (((Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
              (fun pf => (parentEdges pf).card = k)).card : ℝ) *
              (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k + 1 : ℝ) ^ k) *
              (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hcard_fn : (((Finset.univ : Finset ({x // x ∈ S'} → {y // y ∈ insert v S'})).filter
                (fun pf => (parentEdges pf).card = k)).card : ℝ) ≤
                ((Fintype.card ({x // x ∈ S'} → {y // y ∈ insert v S'}) : ℕ) : ℝ) := by
              exact_mod_cast Finset.card_le_univ _
            refine le_trans hcard_fn ?_
            rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hcard_ins, hS'_card]
            push_cast
            exact le_rfl
    calc
      ∑ S' ∈ (Finset.univ.erase v).powersetCard k, _
        ≤ ∑ _S' ∈ (Finset.univ.erase v).powersetCard k,
            ((k + 1 : ℝ) ^ k) * (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) :=
          Finset.sum_le_sum hS'_bound
      _ = (((Finset.univ.erase v).powersetCard k).card : ℝ) *
            (((k + 1 : ℝ) ^ k) * (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((n - 1).choose k : ℕ) : ℝ) *
            (((k + 1 : ℝ) ^ k) * (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k)) := by
          rw [Finset.card_powersetCard]
          simp [Fintype.card_fin]
      _ ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) *
            (((k + 1 : ℝ) ^ k) * (Real.exp (k : ℝ) * p ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans (choose_le_pow_div_factorial (n - 1) k) ?_
          refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n 1) k
      _ = (((k + 1 : ℝ) ^ k) / (k.factorial : ℝ)) * Real.exp (k : ℝ) *
            (((n : ℝ) * p) ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) := by
          rw [mul_pow]; ring
      _ ≤ (Real.exp (k + 1 : ℝ) * Real.exp (k : ℝ)) *
            (((n : ℝ) * p) ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
          exact pow_div_factorial_le_exp (by positivity) k
      _ ≤ (Real.exp 3) ^ k * (((n : ℝ) * p) ^ k * (Real.exp (-((n : ℝ) * p / 4))) ^ k) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← Real.exp_add, ← Real.exp_nat_mul]
          refine Real.exp_le_exp.mpr ?_
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          linarith
      _ = q ^ k := by
          dsimp only [q]
          rw [mul_pow, mul_pow]
          ring
  have hsum_k : ∑ k ∈ K, q ^ k ≤ 2 * q := by
    have hKsub : K ⊆ (Finset.range n).image (· + 1) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkR, hk1, _⟩
      refine Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have := Finset.mem_range.mp hkR; omega
      · omega
    have h1 : ∑ k ∈ K, q ^ k ≤ ∑ k ∈ (Finset.range n).image (· + 1), q ^ k :=
      Finset.sum_le_sum_of_subset_of_nonneg hKsub fun _ _ _ => pow_nonneg hq0 _
    have h2 : ∑ k ∈ (Finset.range n).image (· + 1), q ^ k = q * ∑ j ∈ Finset.range n, q ^ j := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.succ.inj h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
    have hgeom : ∑ j ∈ Finset.range n, q ^ j ≤ 2 := by
      have hmul : (1 - q) * ∑ j ∈ Finset.range n, q ^ j = 1 - q ^ n := by
        have := mul_geom_sum q n
        linarith
      have hqn : 0 ≤ q ^ n := pow_nonneg hq0 n
      have h1q : (1 / 2 : ℝ) ≤ 1 - q := by linarith
      have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range n, q ^ j :=
        Finset.sum_nonneg fun _ _ => pow_nonneg hq0 _
      nlinarith
    calc
      ∑ k ∈ K, q ^ k ≤ q * ∑ j ∈ Finset.range n, q ^ j := by linarith [h1, h2]
      _ ≤ q * 2 := mul_le_mul_of_nonneg_left hgeom hq0
      _ = 2 * q := by ring
  calc
    BondTransfer.prob p (fun D => ¬ TerminalModel.exact (graph D) s t)
      ≤ ∑ v ∈ ({s, t} : Finset (V n)), ∑ k ∈ K, q ^ k :=
        le_trans hstep1 (Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun k hk => hinner v hv k hk)
    _ ≤ ∑ _v ∈ ({s, t} : Finset (V n)), (2 * q) := Finset.sum_le_sum fun _ _ => hsum_k
    _ = (({s, t} : Finset (V n)).card : ℝ) * (2 * q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 4 * q := by
        rw [Finset.card_pair hst]
        norm_num
        ring

private lemma mul_exp_neg_div_four_le {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-(x / 4)) ≤ 32 / x := by
  have hx4 : 0 ≤ x / 4 := by linarith
  have hlb : (x / 4) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (x / 4) :=
    pow_div_factorial_le_exp hx4 2
  have hlb' : x ^ 2 / 32 ≤ Real.exp (x / 4) := by
    have : (Nat.factorial 2 : ℝ) = 2 := by norm_num
    rw [this] at hlb
    linarith
  have hexp_pos : 0 < Real.exp (x / 4) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos hx]
  nlinarith

private lemma cutProbability_lower_bound {m : ℕ} {p ε : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 < ε)
    (hx_big : max (2 / ε) (64 * Real.exp 3) < ((m + 2 : ℕ) : ℝ) * p) :
    1 - (128 * Real.exp 3 + 8 / ε ^ 2) / (((m + 2 : ℕ) : ℝ) * p) ≤
      BondTransfer.prob p (CutFinite.success (0 : Fin (m + 2)) 1 ε (((m + 2 : ℕ) : ℝ) * p)) := by
  set n : ℕ := m + 2
  set x : ℝ := (n : ℝ) * p
  have hx_pos : 0 < x := by
    have h1 : 0 < 2 / ε := div_pos (by norm_num) hε
    exact lt_trans (lt_of_lt_of_le h1 (le_max_left _ _)) hx_big
  have hx_eps : 2 / ε < x := lt_of_le_of_lt (le_max_left _ _) hx_big
  have hx_exp : 64 * Real.exp 3 < x := lt_of_le_of_lt (le_max_right _ _) hx_big
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have := congrArg Fin.val h
    simp [n] at this
  have hq_le : Real.exp 3 * x * Real.exp (-(x / 4)) ≤ 32 * Real.exp 3 / x := by
    have h := mul_exp_neg_div_four_le hx_pos
    calc
      Real.exp 3 * x * Real.exp (-(x / 4))
        = Real.exp 3 * (x * Real.exp (-(x / 4))) := by ring
      _ ≤ Real.exp 3 * (32 / x) := mul_le_mul_of_nonneg_left h (le_of_lt (Real.exp_pos _))
      _ = 32 * Real.exp 3 / x := by ring
  have hq_half : Real.exp 3 * x * Real.exp (-(x / 4)) ≤ 1 / 2 := by
    refine le_trans hq_le ?_
    rw [div_le_iff₀ hx_pos]
    linarith
  have hprob_exact :
      BondTransfer.prob p (fun D => ¬ TerminalModel.exact (graph D) (0 : Fin n) 1) ≤
        128 * Real.exp 3 / x := by
    have h1 := prob_not_exact_le hp0 hp1 (0 : Fin n) 1 h01 hq_half
    change BondTransfer.prob p (fun D => ¬ TerminalModel.exact (graph D) (0 : Fin n) 1) ≤
      4 * (Real.exp 3 * x * Real.exp (-(x / 4))) at h1
    have h4 : 4 * (32 * Real.exp 3 / x) = 128 * Real.exp 3 / x := by ring
    linarith
  have hδ_pos : 0 < (ε / 2) * x := by positivity
  have hp_lt_δ : p < (ε / 2) * x := by
    have h1 : 1 < (ε / 2) * x := by
      have := (div_lt_iff₀ hε).mp hx_eps
      linarith
    linarith
  have hdeg_bound : ∀ v : Fin n,
      BondTransfer.prob p
        (fun D => (ε / 2) * x ≤ |(((graph D).degree v : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p|) ≤
        4 / (ε ^ 2 * x) := by
    intro v
    have hcheb := chebyshev_card_inter hp0 hp1 hδ_pos (starEdges v)
    rw [card_starEdges v] at hcheb
    have hcheb' :
        BondTransfer.prob p
          (fun D => (ε / 2) * x ≤ |(((graph D).degree v : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p|) ≤
          ((n - 1 : ℕ) : ℝ) * p / ((ε / 2) * x) ^ 2 := by
      refine le_trans (prob_mono hp0 hp1 fun D hD => ?_) hcheb
      rwa [degree_graph_eq_card_inter D v] at hD
    refine le_trans hcheb' ?_
    have hn1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hnum : ((n - 1 : ℕ) : ℝ) * p ≤ x := mul_le_mul_of_nonneg_right hn1 hp0
    have hden_pos : 0 < ((ε / 2) * x) ^ 2 := sq_pos_of_pos hδ_pos
    calc
      ((n - 1 : ℕ) : ℝ) * p / ((ε / 2) * x) ^ 2
        ≤ x / ((ε / 2) * x) ^ 2 := div_le_div_of_nonneg_right hnum (le_of_lt hden_pos)
      _ = 4 / (ε ^ 2 * x) := by
          field_simp [ne_of_gt hε, ne_of_gt hx_pos]
          ring
  have hnot_succ :
      ∀ D : Finset (E n), ¬ CutFinite.success (0 : Fin n) 1 ε x D →
        (¬ TerminalModel.exact (graph D) (0 : Fin n) 1) ∨
        ((ε / 2) * x ≤ |(((graph D).degree (0 : Fin n) : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p| ∨
         (ε / 2) * x ≤ |(((graph D).degree (1 : Fin n) : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p|) := by
    intro D hns
    by_cases hex : TerminalModel.exact (graph D) (0 : Fin n) 1
    · right
      have hcut := exists_cut_min_degree D (0 : Fin n) 1 h01
      have hmin_bad : ε * x ≤ |((min ((graph D).degree (0 : Fin n)) ((graph D).degree 1) : ℕ) : ℝ) - x| := by
        by_contra hlt
        push_neg at hlt
        exact hns ⟨hex, hcut, hlt⟩
      have hnx : ((n - 1 : ℕ) : ℝ) * p + p = x := by
        have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hn1]; dsimp only [x]; ring
      have htri : ∀ v : Fin n,
          |(((graph D).degree v : ℕ) : ℝ) - x| ≤
            |(((graph D).degree v : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p| + p := by
        intro v
        have heq_sub : (((graph D).degree v : ℕ) : ℝ) - x =
            ((((graph D).degree v : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p) - p := by linarith
        rw [heq_sub]
        have h1 := abs_sub ((((graph D).degree v : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p) p
        rwa [abs_of_nonneg hp0] at h1
      rcases min_choice ((graph D).degree (0 : Fin n)) ((graph D).degree 1) with hmin | hmin
      · left
        rw [hmin] at hmin_bad
        linarith [htri 0]
      · right
        rw [hmin] at hmin_bad
        linarith [htri 1]
    · left; exact hex
  have hfail_le :
      BondTransfer.prob p (fun D => ¬ CutFinite.success (0 : Fin n) 1 ε x D) ≤
        (128 * Real.exp 3 + 8 / ε ^ 2) / x := by
    have h1 := prob_mono hp0 hp1 hnot_succ
    have h2 := prob_or_le hp0 hp1
      (fun D => ¬ TerminalModel.exact (graph D) (0 : Fin n) 1)
      (fun D =>
        (ε / 2) * x ≤ |(((graph D).degree (0 : Fin n) : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p| ∨
        (ε / 2) * x ≤ |(((graph D).degree (1 : Fin n) : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p|)
    have h3 := prob_or_le hp0 hp1
      (fun D => (ε / 2) * x ≤ |(((graph D).degree (0 : Fin n) : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p|)
      (fun D => (ε / 2) * x ≤ |(((graph D).degree (1 : Fin n) : ℕ) : ℝ) - ((n - 1 : ℕ) : ℝ) * p|)
    have h4 := hdeg_bound 0
    have h5 := hdeg_bound 1
    have hcomb : 128 * Real.exp 3 / x + (4 / (ε ^ 2 * x) + 4 / (ε ^ 2 * x)) =
        (128 * Real.exp 3 + 8 / ε ^ 2) / x := by
      field_simp [ne_of_gt hε, ne_of_gt hx_pos]
      ring
    linarith
  have hcompl := prob_add_compl p (CutFinite.success (0 : Fin n) 1 ε x)
  linarith

private lemma part1
    (p : ℕ → ℝ)
    (hp_bounds : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1)
    (hnp : Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (cutProbability p ε) atTop (𝓝 1) := by
  have hshift : Tendsto (fun m : ℕ => m + 2) atTop atTop :=
    tendsto_add_atTop_nat 2
  have hp_shift : ∀ᶠ m in atTop, 0 ≤ p (m + 2) ∧ p (m + 2) ≤ 1 :=
    hshift.eventually hp_bounds
  have hnp_shift : Tendsto (fun m : ℕ => ((m + 2 : ℕ) : ℝ) * p (m + 2)) atTop atTop :=
    hnp.comp hshift
  have hbig : ∀ᶠ m in atTop, max (2 / ε) (64 * Real.exp 3) < ((m + 2 : ℕ) : ℝ) * p (m + 2) :=
    hnp_shift.eventually (eventually_gt_atTop _)
  set C : ℝ := 128 * Real.exp 3 + 8 / ε ^ 2
  have hlow : ∀ᶠ m in atTop,
      1 - C / (((m + 2 : ℕ) : ℝ) * p (m + 2)) ≤ cutProbability p ε m := by
    filter_upwards [hp_shift, hbig] with m ⟨hp0, hp1⟩ hmbig
    exact cutProbability_lower_bound hp0 hp1 hε hmbig
  have hhigh : ∀ᶠ m in atTop, cutProbability p ε m ≤ 1 := by
    filter_upwards [hp_shift] with m ⟨hp0, hp1⟩
    exact prob_le_one hp0 hp1 _
  have hlim_low : Tendsto (fun m : ℕ => 1 - C / (((m + 2 : ℕ) : ℝ) * p (m + 2))) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun m : ℕ => C / (((m + 2 : ℕ) : ℝ) * p (m + 2))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hnp_shift
    simpa using tendsto_const_nhds.sub hdiv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_low tendsto_const_nhds hlow hhigh

private lemma part2 (r : ℕ) (hr : 0 < r) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1) := by
  refine part1 (CutLimit.log_prob r) ?_ ?_ ε hε
  · have hzero : Tendsto (fun n : ℕ => CutLimit.log_prob r n) atTop (𝓝 0) := by
      have hreal : Tendsto (fun x : ℝ => Real.log x ^ r / (1 * x + 0)) atTop (𝓝 0) :=
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero
      have hcomp := hreal.comp tendsto_natCast_atTop_atTop
      refine hcomp.congr fun n => ?_
      simp [CutLimit.log_prob]
    have hle1 : ∀ᶠ n in atTop, CutLimit.log_prob r n ≤ 1 :=
      hzero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1)) |>.mono fun _ h => le_of_lt h
    filter_upwards [eventually_ge_atTop 1, hle1] with n hn h1
    refine ⟨?_, h1⟩
    unfold CutLimit.log_prob
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hpow : Tendsto (fun n : ℕ => Real.log (n : ℝ) ^ r) atTop atTop :=
      (tendsto_pow_atTop (Nat.ne_of_gt hr)).comp hlog
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold CutLimit.log_prob
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]

theorem main_proof :
    (∀ (p : ℕ → ℝ), (∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1) →
      Tendsto (fun n : ℕ => (n : ℝ) * p n) atTop atTop →
      ∀ ε : ℝ, 0 < ε → Tendsto (cutProbability p ε) atTop (𝓝 1)) ∧
    (∀ (r : ℕ), 0 < r → ∀ ε : ℝ, 0 < ε →
      Tendsto (cutProbability (CutLimit.log_prob r) ε) atTop (𝓝 1)) :=
  ⟨part1, part2⟩

end BoundsAndLimits

end OMA_mo131310_Proof

theorem OMA.solution : type_of% @OMA.S_mo_131310.main :=
  OMA_mo131310_Proof.main_proof
