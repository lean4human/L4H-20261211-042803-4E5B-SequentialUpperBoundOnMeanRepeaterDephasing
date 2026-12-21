import Target



def rp_gap (a b : ℕ) : ℕ := max a b - min a b

def rp_variationFrom (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => rp_gap p a + rp_variationFrom a as

def rp_variation : List ℕ → ℕ
  | [] => 0
  | a::as => rp_variationFrom a as

def rp_merge (xs : List ℕ) (i : ℕ) : List ℕ :=
  xs.take i ++ max (xs[i]?.getD 0) (xs[i + 1]?.getD 0) :: xs.drop (i + 2)

def rp_swapCost (xs : List ℕ) (i : ℕ) : ℕ :=
  rp_gap (xs[i]?.getD 0) (xs[i+1]?.getD 0)

def rp_greedyStep (xs : List ℕ) (i : ℕ) : Prop :=
  i+1 < xs.length ∧ ∀ j, j+1<xs.length →
    max (xs[i]?.getD 0) (xs[i+1]?.getD 0) ≤ max (xs[j]?.getD 0) (xs[j+1]?.getD 0)

def rp_greedyRun (xs history : List ℕ) : Prop :=
  history.foldr (fun i rest ys => rp_greedyStep ys i ∧ rest (rp_merge ys i))
    (fun ys => ys.length ≤ 1) xs

def rp_runCost (xs history : List ℕ) : ℕ :=
  history.foldr (fun i rest ys => rp_swapCost ys i + rest (rp_merge ys i))
    (fun _ => 0) xs

def rp_withPrev (p : Option ℕ) (xs : List ℕ) : ℕ :=
  match p with | none => rp_variation xs | some a => rp_variationFrom a xs

def rp_prevCondition (p : Option ℕ) (xs : List ℕ) (i : ℕ) : Prop :=
  ∀ a, p = some a → i = 0 →
    max (xs[0]?.getD 0) (xs[1]?.getD 0) ≤ max a (xs[0]?.getD 0)

theorem rp_gap_le_left (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    rp_gap c b ≤ rp_gap c a := by
  simp [rp_gap, max_eq_left (hab.trans hbc), min_eq_right (hab.trans hbc),
    max_eq_left hbc, min_eq_right hbc]
  omega

theorem rp_withPrev_cons (p : Option ℕ) (a : ℕ) (xs : List ℕ) :
    rp_withPrev p (a::xs) = (p.map (fun b => rp_gap b a)).getD 0 + rp_withPrev (some a) xs := by
  cases p <;> simp [rp_withPrev, rp_variation, rp_variationFrom]

theorem rp_greedy_tail (a : ℕ) (xs : List ℕ) (i : ℕ)
    (h : rp_greedyStep (a::xs) (i+1)) : rp_greedyStep xs i := by
  constructor
  · simp [rp_greedyStep] at h
    omega
  · intro j hj
    have hh := h.2 (j+1) (by simp; omega)
    simpa [Nat.add_assoc] using hh

theorem rp_merge_tail (a : ℕ) (xs : List ℕ) (i : ℕ) :
    rp_merge (a::xs) (i+1) = a :: rp_merge xs i := by
  simp [rp_merge, Nat.add_assoc]

theorem rp_cost_tail (a : ℕ) (xs : List ℕ) (i : ℕ) :
    rp_swapCost (a::xs) (i+1) = rp_swapCost xs i := by
  simp [rp_swapCost, Nat.add_assoc]

theorem rp_step_zero (p : Option ℕ) (a b : ℕ) (xs : List ℕ)
    (h : rp_greedyStep (a::b::xs) 0) (hp : rp_prevCondition p (a::b::xs) 0) :
    rp_swapCost (a::b::xs) 0 + rp_withPrev p (rp_merge (a::b::xs) 0) ≤
      rp_withPrev p (a::b::xs) := by
  have hp' : ∀ c, p = some c → max a b ≤ max c a := by
    intro c hc
    simpa using hp c hc rfl
  have hn : ∀ c cs, xs = c::cs → max a b ≤ max b c := by
    intro c cs hc
    subst xs
    have hh := h.2 1 (by simp)
    simpa using hh
  simp only [rp_swapCost, rp_merge, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some, List.take_zero, List.nil_append, List.drop_succ_cons, List.drop_zero]
  rw [rp_withPrev_cons p, rp_withPrev_cons p, rp_withPrev_cons (some a)]
  simp only [Option.map_some, Option.getD_some]
  rcases le_total a b with hab|hba
  · rw [max_eq_right hab]
    cases p with
    | none => simp
    | some c =>
      simp only [Option.map_some, Option.getD_some]
      by_cases he : a=b
      · subst b; omega
      · have hc : b≤c := by
          have hpc:=hp' c rfl
          rw [max_eq_right hab] at hpc
          omega
        have hd := rp_gap_le_left a b c hab hc
        omega
  · rw [max_eq_left hba]
    cases xs with
    | nil =>
      simp [rp_withPrev, rp_variationFrom, rp_gap, max_comm, min_comm, Nat.add_comm]
    | cons c cs =>
      have hbc := hn c cs rfl
      by_cases he : a=b
      · subst b; simp [rp_withPrev, rp_gap]
      · have hac : a≤c := by rw [max_eq_left hba] at hbc; omega
        have hd := rp_gap_le_left b a c hba hac
        simp only [rp_withPrev, rp_variationFrom]
        have hsym : rp_gap a c = rp_gap c a := by simp [rp_gap, max_comm, min_comm]
        have hsym' : rp_gap b c = rp_gap c b := by simp [rp_gap, max_comm, min_comm]
        rw [hsym, hsym']
        omega

theorem rp_step_bound (p : Option ℕ) (xs : List ℕ) (i : ℕ)
    (h : rp_greedyStep xs i) (hp : rp_prevCondition p xs i) :
    rp_swapCost xs i + rp_withPrev p (rp_merge xs i) ≤ rp_withPrev p xs := by
  induction i generalizing p xs with
  | zero =>
    match xs with
    | [] => simp [rp_greedyStep] at h
    | [_] => simp [rp_greedyStep] at h
    | a::b::ys => exact rp_step_zero p a b ys h hp
  | succ i ih =>
    cases xs with
    | nil => simp [rp_greedyStep] at h
    | cons a ys =>
      have ht := rp_greedy_tail a ys i h
      have hprev : rp_prevCondition (some a) ys i := by
        intro c hc hi
        simp at hc
        subst c
        subst i
        have hh := h.2 0 (by have hh:=h.1; simp at hh ⊢; omega)
        simpa using hh
      have hr := ih (some a) ys ht hprev
      rw [rp_merge_tail, rp_cost_tail, rp_withPrev_cons, rp_withPrev_cons]
      omega

theorem rp_run_bound (xs history : List ℕ) (h : rp_greedyRun xs history) :
    rp_runCost xs history ≤ rp_variation xs := by
  induction history generalizing xs with
  | nil => simp [rp_runCost]
  | cons i is ih =>
    have hs : rp_greedyStep xs i ∧ rp_greedyRun (rp_merge xs i) is := h
    have hstep := rp_step_bound none xs i hs.1 (by simp [rp_prevCondition])
    have hi := ih (rp_merge xs i) hs.2
    change rp_swapCost xs i + rp_runCost (rp_merge xs i) is ≤ rp_variation xs
    change rp_swapCost xs i + rp_variation (rp_merge xs i) ≤ rp_variation xs at hstep
    omega



noncomputable def rp_mass (p : ℝ) (k : ℕ) : ℝ := p*(1-p)^k

theorem rp_mass_nonneg {p : ℝ} (hp : 0≤p) (hp1 : p≤1) (k : ℕ) : 0 ≤ rp_mass p k := by
  unfold rp_mass
  positivity

theorem rp_mass_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) : HasSum (rp_mass p) 1 := by
  have hq : 0≤1-p := by linarith
  have hq1 : 1-p<1 := by linarith
  have hs := (hasSum_geometric_of_lt_one hq hq1).mul_left p
  convert hs using 1
  unfold rp_mass
  · congr 1
  · rw [show 1 - (1-p)=p by ring, mul_inv_cancel₀ hp.ne']

theorem rp_moment_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    HasSum (fun k : ℕ => (k:ℝ)*rp_mass p k) ((1-p)/p) := by
  have hq : ‖1-p‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg (by linarith)]; linarith
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left p
  convert hs using 1
  · ext k
    simp [rp_mass]
    ring
  · rw [show 1-(1-p)=p by ring]
    field_simp [hp.ne']

def rp_orderedPairEquiv : (ℕ×ℕ) ≃ {x : ℕ×ℕ // x.2 ≤ x.1} where
  toFun := fun x => ⟨(x.1+x.2,x.1),by omega⟩
  invFun := fun x => (x.1.2,x.1.1-x.1.2)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by
    rintro ⟨⟨a,b⟩,h⟩
    apply Subtype.ext
    simp
    omega

theorem rp_gap_sub_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    HasSum (fun x : {x : ℕ×ℕ // x.2≤x.1} => ((x.val.1-x.val.2:ℕ):ℝ)*(rp_mass p x.val.1*rp_mass p x.val.2))
      ((1-p)/(p*(2-p))) := by
  let q : ℝ := 1-p
  have hq : 0≤q := by dsimp [q]; linarith
  have hq1 : q<1 := by dsimp [q]; linarith
  have hq2 : q^2<1 := by nlinarith
  have ha : HasSum (fun a : ℕ => (q^2)^a) (1-q^2)⁻¹ :=
    hasSum_geometric_of_lt_one (sq_nonneg q) hq2
  have hb : HasSum (fun d : ℕ => (d:ℝ)*q^d) (q/(1-q)^2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs,abs_of_nonneg hq])
  have hs := ha.summable.mul_of_nonneg hb.summable (fun _ => pow_nonneg (sq_nonneg q) _) (fun _ => by positivity)
  have hsum := (ha.summable.tsum_mul_tsum hb.summable hs).symm
  rw [ha.tsum_eq,hb.tsum_eq] at hsum
  have hprod := (hs.hasSum_iff.mpr hsum).mul_left (p*p)
  let F : (ℕ×ℕ) → ℝ := fun x => ((x.1-x.2:ℕ):ℝ)*(rp_mass p x.1*rp_mass p x.2)
  have hsub : HasSum (fun x : {x : ℕ×ℕ // x.2≤x.1} => F x)
      (q/(p*(2-p))) := by
    apply rp_orderedPairEquiv.hasSum_iff.mp
    convert hprod using 1
    · ext x
      rcases x with ⟨a,d⟩
      simp [F, rp_orderedPairEquiv, rp_mass, q, pow_add, ← pow_mul]
      ring_nf
    · have hqeq : 1-q = p := by dsimp [q]; ring
      have hqeq2 : 1-q^2=p*(2-p) := by dsimp [q]; ring
      rw [hqeq, hqeq2]
      field_simp [hp.ne', show 2-p ≠ 0 by linarith]
  exact hsub

theorem rp_gap_pos_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    HasSum (fun x : ℕ×ℕ => ((x.1-x.2:ℕ):ℝ)*(rp_mass p x.1*rp_mass p x.2))
      ((1-p)/(p*(2-p))) := by
  let F : (ℕ×ℕ) → ℝ := fun x => ((x.1-x.2:ℕ):ℝ)*(rp_mass p x.1*rp_mass p x.2)
  let s : Set (ℕ×ℕ) := {x | x.2≤x.1}
  have hsub : HasSum (fun x : s => F x) ((1-p)/(p*(2-p))) := rp_gap_sub_sum hp hp1
  have hind : HasSum (s.indicator F) ((1-p)/(p*(2-p))) :=
    hasSum_subtype_iff_indicator.mp hsub
  have heq : s.indicator F = F := by
    ext x
    by_cases h : x.2≤x.1
    · simp [s,h]
    · have hz : x.1-x.2=0 := by omega
      simp [s,F,h,hz]
  rwa [heq] at hind

theorem rp_pair_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) :
    HasSum (fun x : ℕ×ℕ => (rp_gap x.1 x.2:ℝ)*(rp_mass p x.1*rp_mass p x.2))
      (2*(1-p)/(p*(2-p))) := by
  have ha := rp_gap_pos_sum hp hp1
  have hb : HasSum (fun x : ℕ×ℕ => ((x.2-x.1:ℕ):ℝ)*(rp_mass p x.1*rp_mass p x.2))
      ((1-p)/(p*(2-p))) := by
    have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ha
    convert h using 1
    ext x
    simp [mul_comm]
  convert ha.add hb using 1
  · ext x
    unfold rp_gap
    have h : max x.1 x.2 - min x.1 x.2 = x.1-x.2+(x.2-x.1) := by omega
    rw [h,Nat.cast_add]
    ring
  · ring



noncomputable def rp_weight (p : ℝ) {n : ℕ} (f : Fin n → ℕ) : ℝ :=
  ∏ i, rp_mass p (f i)

theorem rp_weight_nonneg {p : ℝ} (hp : 0≤p) (hp1 : p≤1) {n : ℕ} (f : Fin n → ℕ) :
    0 ≤ rp_weight p f := by
  unfold rp_weight
  exact Finset.prod_nonneg (fun i _ => rp_mass_nonneg hp hp1 (f i))

theorem rp_weight_cons (p : ℝ) {n : ℕ} (a : ℕ) (f : Fin n → ℕ) :
    rp_weight p (Fin.cons a f) = rp_mass p a * rp_weight p f := by
  simp [rp_weight, Fin.prod_univ_succ]

theorem rp_mul_hasSum {α β : Type*} {f : α → ℝ} {g : β → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    HasSum (fun x : α×β => f x.1*g x.2) (a*b) := by
  have hs := hf.summable.mul_of_nonneg hg.summable hf0 hg0
  apply hs.hasSum_iff.mpr
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum hg.summable hs]

theorem rp_weight_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) (n : ℕ) :
    HasSum (fun f : Fin n → ℕ => rp_weight p f) 1 := by
  induction n with
  | zero =>
    have : Unique (Fin 0 → ℕ) := Pi.uniqueOfIsEmpty _
    simp [rp_weight]
  | succ n ih =>
    have hs := rp_mul_hasSum (rp_mass_sum hp hp1) ih
      (rp_mass_nonneg hp.le hp1.le) (rp_weight_nonneg hp.le hp1.le)
    apply (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).hasSum_iff.mp
    convert hs using 1
    · ext a
      exact rp_weight_cons p a.1 a.2
    · ring

def rp_ready {n : ℕ} (f : Fin n → ℕ) : List ℕ := List.ofFn (fun i => (f i).succ)

theorem rp_ready_cons {n : ℕ} (a : ℕ) (f : Fin n → ℕ) :
    rp_ready (Fin.cons a f) = a.succ :: rp_ready f := by simp [rp_ready, List.ofFn_succ]

theorem rp_gap_succ (a b : ℕ) : rp_gap a.succ b.succ = rp_gap a b := by unfold rp_gap; omega

theorem rp_variation_cons_cons {n : ℕ} (a b : ℕ) (f : Fin n → ℕ) :
    rp_variation (rp_ready (Fin.cons a (Fin.cons b f))) =
      rp_gap a b + rp_variation (rp_ready (Fin.cons b f)) := by
  simp only [rp_ready_cons, rp_variation, rp_variationFrom, rp_gap_succ]

theorem rp_head_gap_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) (n : ℕ) :
    HasSum (fun f : Fin (n+2) → ℕ => (rp_gap (f 0) (f 1):ℝ)*rp_weight p f)
      (2*(1-p)/(p*(2-p))) := by
  have hs := rp_mul_hasSum (rp_pair_sum hp hp1) (rp_weight_sum hp hp1 n)
    (fun x => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (rp_mass_nonneg hp.le hp1.le x.1) (rp_mass_nonneg hp.le hp1.le x.2)))
    (rp_weight_nonneg hp.le hp1.le)
  let e : ((ℕ×ℕ)×(Fin n → ℕ)) ≃ (Fin (n+2) → ℕ) :=
    (Equiv.prodAssoc ℕ ℕ (Fin n → ℕ)).trans
      ((Equiv.prodCongr (Equiv.refl ℕ) (Fin.consEquiv (fun _ : Fin (n+1) => ℕ))).trans
        (Fin.consEquiv (fun _ : Fin (n+2) => ℕ)))
  apply e.hasSum_iff.mp
  convert hs using 1
  · ext x
    rcases x with ⟨⟨a,b⟩,f⟩
    let g : Fin (n+2) → ℕ := Fin.cons a (Fin.cons b f)
    change (rp_gap (g 0) (g 1):ℝ) * rp_weight p g = _
    have h0 : g 0=a := by simp [g]
    have h1 : g 1=b := by change g (Fin.succ 0)=b; simp [g]
    rw [h0,h1]
    simp [g,rp_weight_cons]
    ring
  · ring

theorem rp_variation_sum {p : ℝ} (hp : 0<p) (hp1 : p<1) (n : ℕ) :
    HasSum (fun f : Fin (n+1) → ℕ => (rp_variation (rp_ready f):ℝ)*rp_weight p f)
      ((n:ℝ)*(2*(1-p)/(p*(2-p)))) := by
  induction n with
  | zero =>
    have hzero : ∀ f : Fin 1 → ℕ, rp_variation (rp_ready f)=0 := by
      intro f
      simp [rp_ready, List.ofFn_succ, rp_variation, rp_variationFrom]
    simp [hzero]
  | succ n ih =>
    have ht := rp_mul_hasSum (rp_mass_sum hp hp1) ih
      (rp_mass_nonneg hp.le hp1.le) (fun f => mul_nonneg (Nat.cast_nonneg _) (rp_weight_nonneg hp.le hp1.le f))
    have htail : HasSum (fun f : Fin (n+2) → ℕ =>
      (rp_variation (rp_ready (fun i : Fin (n+1) => f i.succ)):ℝ)*rp_weight p f)
        ((n:ℝ)*(2*(1-p)/(p*(2-p)))) := by
      apply (Fin.consEquiv (fun _ : Fin (n+2) => ℕ)).hasSum_iff.mp
      convert ht using 1
      · ext x
        rcases x with ⟨a,f⟩
        let g : Fin (n+2) → ℕ := Fin.cons a f
        change (rp_variation (rp_ready (fun i : Fin (n+1) => g i.succ)):ℝ) * rp_weight p g = _
        simp [g,rp_weight_cons]
        ring
      · ring
    have h := (rp_head_gap_sum hp hp1 n).add htail
    convert h using 1
    · ext f
      have hv : rp_variation (rp_ready f) = rp_gap (f 0) (f 1) + rp_variation (rp_ready (fun i : Fin (n+1) => f i.succ)) := by
        obtain ⟨⟨a,g⟩,he⟩ := (Fin.consEquiv (fun _ : Fin (n+2) => ℕ)).surjective f
        have he' : Fin.cons a g = f := he
        subst f
        obtain ⟨⟨b,k⟩,he⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).surjective g
        have he' : Fin.cons b k = g := he
        subst g
        change rp_variation (rp_ready (Fin.cons a (Fin.cons b k))) = rp_gap a b + rp_variation (rp_ready (Fin.cons b k))
        exact rp_variation_cons_cons a b k
      rw [hv,Nat.cast_add]
      ring
    · push_cast
      ring



theorem rp_bound {n : ℕ} (hn : 8<n) {p : ℝ} (hp : 0<p) (hp1 : p<1)
    (histories : (Fin n → ℕ) → List ℕ)
    (h : ∀ f, rp_greedyRun (rp_ready f) (histories f)) :
    let weightedCost := fun f : Fin n → ℕ =>
      (rp_runCost (rp_ready f) (histories f):ℝ)*rp_weight p f
    Summable weightedCost ∧ tsum weightedCost < ((n-1:ℕ):ℝ)/p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let w := fun f : Fin (k+1) → ℕ => (rp_runCost (rp_ready f) (histories f):ℝ)*rp_weight p f
  let W := fun f : Fin (k+1) → ℕ => (rp_variation (rp_ready f):ℝ)*rp_weight p f
  have hs := (rp_variation_sum hp hp1 k).summable
  have hle : ∀ f, w f ≤ W f := fun f =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast rp_run_bound (rp_ready f) (histories f) (h f))
      (rp_weight_nonneg hp.le hp1.le _)
  have h0 : ∀ f, 0 ≤ w f := fun f => mul_nonneg (Nat.cast_nonneg _) (rp_weight_nonneg hp.le hp1.le _)
  have hw := Summable.of_nonneg_of_le h0 hle hs
  refine ⟨hw, ?_⟩
  have hsum := hw.tsum_le_tsum hle hs
  rw [(rp_variation_sum hp hp1 k).tsum_eq] at hsum
  have hk : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0<k)
  have hb : 2*(1-p)/(p*(2-p)) < 1/p := by
    apply (div_lt_div_iff₀ (mul_pos hp (by linarith)) hp).mpr
    nlinarith
  have hlt := mul_lt_mul_of_pos_left hb hk
  exact hsum.trans_lt (by simpa [div_eq_mul_inv] using hlt)

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  dsimp only
  intro histories h
  have hp := Real.exp_pos (-(800:ℝ)/(22*(n:ℝ)))
  have hp1 : Real.exp (-(800:ℝ)/(22*(n:ℝ)))<1 := by
    apply Real.exp_lt_one_iff.mpr
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  exact rp_bound hn hp hp1 histories h
