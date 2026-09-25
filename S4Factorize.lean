/-
# T3：S₄ 宇称因子化（Theorem 2/3' 的代数核心，纯 core 版）

**数学内容**（对应路线A定理2/3'的有限维骨架）：
分解 ω = ω_o + ω_e（奇/偶模式部），则 S₄ 的被积函数
⟨ω, S·ω⟩|ω|²（5 因子乘积）按多线性展开为 2⁵=32 项宇称标记乘积：
- 奇数个 ω_o 因子的项（16 项）：奇宇称和 ≠ 0 ⇒ 零模系数**结构性为零**；
- 偶数个 ω_o 因子的项（16 项）：存活，但每项含 ≥ 1 个 ω_e 因子
  ——解析侧 |存活项| ≤ ‖ω‖∞⁴·‖ω_e‖∞（Hölder，未形式化），
  即 |S₄| ≤ C·‖ω‖∞⁴·‖ω_e‖∞/‖ω‖₄⁴（Theorem 2/3'）。
- 推论（= 定理 1 经因子化路线重推导）：ω_e ≡ 0 时存活项各含零因子、
  奇宇称项结构性为零（**需因子数 n 为奇**，n=5 时成立）⇒ S₄ = 0。

**本文件内容**：
1. `sumL` 有限和分析引理（append/加法拆分/常数提出/Fubini/flatMap/filter 分拆）；
2. FC 加法（点态）+ 配对支撑互不相交条件下的左分配律（系数级）；
3. 统一宇称传播 `mul_parity`（Bool 异或形式）；
4. `ParityData`（奇/偶规范数据：实支撑+列表双重宇称 ⇒ 不相交自动成立）；
5. 2ⁿ 项选择展开 `prod_expansion`（prodSums = Σ selTerms，右结合，
   selTerms 双标志：(term, 奇宇称, 是否全选 f)）；
6. 主定理：`S4_factorize_structure`（存活项=偶宇称项）+
   `S4_zero_of_even_zero`（定理 1 因子化重推导，需 n 奇）。

**诚实边界**：范数与 Hölder 不在 core；机器验证的是因子化的组合结构。
T2 直接证明全奇情形；本文件经展开路线重推导并给出存活项结构。

**公理**：[propext, Classical.choice, Quot.sound]（标准三，无 sorry）。
-/

import Init
import LambdaAll2

open LambdaAll.FC

namespace LambdaAll

/-! ## 有限和引理（续 LambdaAll2） -/

theorem sumL_append {l1 l2 : List Int} :
    sumL (l1 ++ l2) = sumL l1 + sumL l2 := by
  induction l1 with
  | nil => exact (Int.zero_add _).symm
  | cons a l ih => simp only [List.cons_append, sumL_cons]; rw [ih]; omega

theorem mem_cons_two {a : α} {b c : α} (h : a ∈ [b, c]) : a = b ∨ a = c := by
  rcases List.mem_cons.mp h with h1 | h2
  · exact Or.inl h1
  · rcases List.mem_cons.mp h2 with h3 | h4
    · exact Or.inr h3
    · exact (List.not_mem_nil h4).elim

theorem sumL_map_distrib {l : List α} {F G : α → Int}
    (h : ∀ x ∈ l, F x = G x) :
    sumL (l.map F) = sumL (l.map G) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have h1 : F a = G a := h a (by simp)
    have h2 : sumL (l.map F) = sumL (l.map G) :=
      ih (fun x hx => h x (by simp [hx]))
    show F a + sumL (l.map F) = G a + sumL (l.map G)
    rw [h1, h2]

/-- 逐项和拆分：Σ (F + G) = ΣF + ΣG。 -/
theorem sumL_add_map {l : List α} (F G : α → Int) :
    sumL (l.map (fun v => F v + G v)) = sumL (l.map F) + sumL (l.map G) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, sumL_cons]
    rw [ih]; omega

/-- 常数因子提出：Σ (c·f) = c·Σf。 -/
theorem sumL_const_mul {l : List α} (c : Int) (f : α → Int) :
    sumL (l.map (fun v => c * f v)) = c * sumL (l.map f) := by
  induction l with
  | nil => exact (Int.mul_zero c).symm
  | cons a l ih =>
    simp only [List.map_cons, sumL_cons]
    rw [ih, Int.mul_add]

/-- 有限和 Fubini（双重求和交换）。 -/
theorem sumL_fubini {l1 : List α} {l2 : List β}
    (x : α → Int) (y : α → β → Int) :
    sumL (l1.map (fun p => x p * sumL (l2.map (fun q => y p q)))) =
    sumL (l2.map (fun q => sumL (l1.map (fun p => x p * y p q)))) := by
  induction l1 with
  | nil =>
      show (0 : Int) = sumL (l2.map (fun q => sumL (List.map (fun p => x p * y p q) [])))
      refine (sumL_eq_zero (fun q hq => ?_)).symm
      obtain ⟨a, _, ha⟩ := List.mem_map.mp hq
      simp only [List.map_nil, sumL_nil] at ha
      omega
  | cons a l ih =>
    have hom : sumL (l2.map (fun q => x a * y a q)) =
        x a * sumL (l2.map (fun q => y a q)) :=
      sumL_const_mul (x a) (fun q => y a q) (l := l2)
    have split : sumL (l2.map (fun q => x a * y a q +
        sumL (l.map (fun p => x p * y p q)))) =
        sumL (l2.map (fun q => x a * y a q)) +
        sumL (l2.map (fun q => sumL (l.map (fun p => x p * y p q)))) :=
      sumL_add_map _ _
    show (x a * sumL (l2.map (fun q => y a q))) +
        sumL (l.map (fun p => x p * sumL (l2.map (fun q => y p q)))) =
      sumL (l2.map (fun q => x a * y a q +
        sumL (l.map (fun p => x p * y p q))))
    rw [ih, split, hom]

/-- flatMap 二元拆分。 -/
theorem sumL_flatMap_two {l : List γ} (A B : γ → FC) (Φ : FC → Int) :
    sumL ((l.flatMap (fun p => [A p, B p])).map Φ) =
    sumL (l.map (fun p => Φ (A p))) + sumL (l.map (fun p => Φ (B p))) := by
  induction l with
  | nil => rfl
  | cons p0 r ih =>
    simp only [List.flatMap_cons, List.map_cons, List.cons_append,
      List.map_append, sumL_append, List.map_nil, sumL_nil, sumL_cons]
    rw [ih]; omega

/-- filter 分拆：全和 = 通过项之和 + 被滤除项之和。 -/
theorem sumL_filter_split {l : List γ} (p : γ → Bool) (Φ : γ → Int) :
    sumL (l.map Φ) = sumL ((l.filter p).map Φ) +
      sumL ((l.filter (fun v => !(p v))).map Φ) := by
  induction l with
  | nil => rfl
  | cons a r ih =>
    by_cases hp : p a = true
    · have hpos : ((a :: r).filter p) = a :: r.filter p := by
        simp [List.filter_cons, hp]
      have hneg : ((a :: r).filter (fun v => !(p v))) = r.filter (fun v => !(p v)) := by
        simp [List.filter_cons, hp]
      rw [hpos, hneg, List.map_cons, List.map_cons, sumL_cons, sumL_cons]
      omega
    · have hf : p a = false := by
        cases hpf : p a with
        | true => exact absurd hpf hp
        | false => rfl
      have hpos : ((a :: r).filter p) = r.filter p := by
        simp [List.filter_cons, hf]
      have hneg : ((a :: r).filter (fun v => !(p v))) = a :: r.filter (fun v => !(p v)) := by
        simp [List.filter_cons, hf]
      rw [hpos, hneg, List.map_cons, List.map_cons, sumL_cons, sumL_cons]
      omega

/-- 正向 flatMap 合并（系数形式，避免高阶模式匹配）。 -/
theorem sumL_two_maps_flatMap {l : List γ} (A B : γ → FC) (k) :
    sumL (l.map (fun t => (A t).c k)) + sumL (l.map (fun t => (B t).c k)) =
    sumL ((l.flatMap (fun t => [A t, B t])).map (fun (u : FC) => u.c k)) := by
  induction l with
  | nil => simp
  | cons p0 r ih =>
    simp only [List.flatMap_cons, List.map_cons, sumL_cons,
      List.cons_append, List.map_append, sumL_append, List.map_nil, sumL_nil]
    omega

/- flatMap 配对首分量交换（FC 与带标志对的系数一致性）。 -/
theorem sumL_flatMap_pair_comm {l : List γ} {σ : Type} (A B : γ → FC)
    (P Q : γ → σ) (k) :
    sumL ((l.flatMap (fun t => [A t, B t])).map (fun (u : FC) => u.c k)) =
    sumL (((l.flatMap (fun t => [(A t, P t), (B t, Q t)])).map
      (fun p : FC × σ => p.1.c k))) := by
  induction l with
  | nil => simp
  | cons p0 r ih =>
    simp only [List.flatMap_cons, List.map_cons, sumL_cons,
      List.cons_append, List.map_append, sumL_append, List.map_nil, sumL_nil]
    omega

/-! ## FC 加法与分配律（系数级） -/

/-- 零系数函数。 -/
def zeroFC : FC where
  c := fun _ => 0
  supp := []
  zero_outside := fun _ _ => rfl

instance : Zero FC := ⟨zeroFC⟩

@[simp] theorem zeroFC_c (k) : (0 : FC).c k = 0 := by rfl

theorem mulC_zero_left (h : FC) (k) : mulC (0 : FC) h k = 0 := by rfl

theorem mulC_of_zero_coeffs (f h : FC) (hz : ∀ q, h.c q = 0) (k) :
    mulC f h k = 0 := by
  refine sumL_eq_zero (fun x hx => ?_)
  obtain ⟨p, _, hx_eq⟩ := List.mem_map.mp hx
  rw [← hx_eq, hz _, Int.mul_zero]

/-- FC 加法：点态相加，支撑取并。 -/
def addFC (f g : FC) : FC where
  c := fun k => f.c k + g.c k
  supp := f.supp ++ g.supp
  zero_outside := by
    intro k hk
    have h1 : f.c k = 0 := f.zero_outside k (fun h => hk (by simp [h]))
    have h2 : g.c k = 0 := g.zero_outside k (fun h => hk (by simp [h]))
    show f.c k + g.c k = 0
    rw [h1, h2]; rfl

instance : Add FC := ⟨addFC⟩

theorem addFC_c (f g : FC) (k) : (f + g).c k = f.c k + g.c k := rfl

/-- 左分配（系数级）。不相交假设：一方支撑列表上另一方系数为零
（避免并集支撑双计）——奇/偶规范数据自动满足（`ParityData`）。 -/
theorem mulC_left_distrib_disj (f g h : FC) (k)
    (h1 : ∀ p ∈ f.supp, g.c p = 0) (h2 : ∀ p ∈ g.supp, f.c p = 0) :
    mulC (f + g) h k = mulC f h k + mulC g h k := by
  have key : sumL (((f.supp ++ g.supp).map
      (fun p => (f.c p + g.c p) * h.c (subP k p)))) =
      sumL (f.supp.map (fun p => f.c p * h.c (subP k p))) +
      sumL (g.supp.map (fun p => g.c p * h.c (subP k p))) := by
    rw [List.map_append, sumL_append]
    have eqF : sumL (f.supp.map (fun p => (f.c p + g.c p) * h.c (subP k p))) =
        sumL (f.supp.map (fun p => f.c p * h.c (subP k p))) := by
      refine sumL_map_distrib (fun p hp => ?_)
      rw [h1 p hp, Int.add_zero]
    have eqG : sumL (g.supp.map (fun p => (f.c p + g.c p) * h.c (subP k p))) =
        sumL (g.supp.map (fun p => g.c p * h.c (subP k p))) := by
      refine sumL_map_distrib (fun p hp => ?_)
      rw [h2 p hp, Int.zero_add]
    rw [eqF, eqG]
  show sumL ((f.supp ++ g.supp).map
      (fun p => (f.c p + g.c p) * h.c (subP k p))) = _
  exact key

/-! ## 统一宇称传播 -/

def parityOf : Bool → (Int × Int × Int) → Prop
  | true, k => InLamO k
  | false, k => InLamE k

theorem lamE_disj_lamO {p : Int × Int × Int} (h : InLamE p) : ¬ InLamO p :=
  fun ho => odd_not_even ho.1 h.1

/-- 宇称同态：乘积实支撑宇称 = 因子宇称的异或。 -/
theorem mul_parity (f g : FC) (bf bg : Bool)
    (hf : SuppIn f (parityOf bf)) (hg : SuppIn g (parityOf bg)) :
    SuppIn (f * g) (parityOf (bf ^^ bg)) := by
  cases bf with
  | false =>
      cases bg with
      | false => exact mul_lamE_lamE _ _ hf hg
      | true => exact mul_lamE_lamO _ _ hf hg
  | true =>
      cases bg with
      | false => exact mul_lamO_lamE _ _ hf hg
      | true => exact mul_lamO_lamO _ _ hf hg

/-- Nat 奇偶的 Bool 桥。 -/
theorem bool_parity_succ (n : Nat) :
    ((n + 1) % 2 == 1) = !((n % 2 == 1)) := by
  rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
  · have e1 : (n + 1) % 2 = 1 := by omega
    have e2 : (n % 2 == 1) = false := by rw [h]; rfl
    rw [e1, e2]; rfl
  · have e1 : (n + 1) % 2 = 0 := by omega
    have e2 : (n % 2 == 1) = true := by rw [h]; rfl
    rw [e1, e2]; rfl

/-! ## 奇/偶规范数据 -/

/-- 奇/偶配对数据：实支撑宇称 + 支撑列表宇称（⇒ 互不相交）。 -/
structure ParityData where
  f : FC
  g : FC
  hf : SuppIn f InLamO
  hg : SuppIn g InLamE
  hfL : ∀ p ∈ f.supp, InLamO p
  hgL : ∀ q ∈ g.supp, InLamE q

theorem ParityData.disj_l (d : ParityData) : ∀ p ∈ d.f.supp, d.g.c p = 0 :=
  fun p hp => d.g.zero_outside p
    (fun hmem => lamO_disj_lamE (d.hfL p hp) (d.hgL p hmem))

theorem ParityData.disj_r (d : ParityData) : ∀ p ∈ d.g.supp, d.f.c p = 0 :=
  fun p hp => d.f.zero_outside p
    (fun hmem => lamE_disj_lamO (d.hgL p hp) (d.hfL p hmem))

/-! ## 选择展开 -/

/-- 全和乘积（右结合）：(f₁+g₁)·((f₂+g₂)·…)。空表约定 0（定理限非空）。 -/
def prodSums : List ParityData → FC
  | [] => 0
  | [d] => d.f + d.g
  | d :: rest => (d.f + d.g) * prodSums rest

/-- 2ⁿ 项选择（右结合），双标志：(选择乘积, 奇宇称, 是否全选 f)。 -/
def selTerms : List ParityData → List (FC × Bool × Bool)
  | [] => []
  | [d] => [(d.f, true, true), (d.g, false, false)]
  | d :: rest => (selTerms rest).flatMap (fun t =>
      [(d.f * t.1, true ^^ t.2.1, t.2.2), (d.g * t.1, false ^^ t.2.1, false)])

theorem selTerms_parity (ds : List ParityData) :
    ∀ t ∈ selTerms ds, SuppIn t.1 (parityOf t.2.1) := by
  induction ds with
  | nil => intro t h; simp [selTerms] at h
  | cons d rest ih =>
    cases rest with
    | nil =>
      intro t h
      simp only [selTerms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact d.hf
      · exact d.hg
    | cons f2 r =>
      intro t h
      obtain ⟨t0, ht0, hmem⟩ := List.mem_flatMap.mp h
      rcases mem_cons_two hmem with rfl | rfl
      · exact mul_parity _ _ true t0.2.1 d.hf (ih t0 ht0)
      · exact mul_parity _ _ false t0.2.1 d.hg (ih t0 ht0)

/-- 奇宇称选择项零模消失（选择规则核心）。 -/
theorem selTerm_odd_zero (ds : List ParityData) {t : FC × Bool × Bool}
    (hmem : t ∈ selTerms ds) (hb : t.2.1 = true) : zeroMode t.1 = 0 := by
  have hpar := selTerms_parity ds t hmem
  rw [hb] at hpar
  refine Classical.byContradiction (fun hc => ?_)
  exact lamO_disj_lamE (hpar (0, 0, 0) hc) zero_lamE

/-- 非全 f 选择（含 ≥1 个 g 选择）在全部 g ≡ 0 时系数全为零。 -/
theorem selTerms_notAllF_zero (ds : List ParityData)
    (hg0 : ∀ d ∈ ds, d.g = 0) :
    ∀ t ∈ selTerms ds, t.2.2 = false → ∀ k, t.1.c k = 0 := by
  induction ds with
  | nil => intro t h; simp [selTerms] at h
  | cons d rest ih =>
    have hd0 : d.g = 0 := hg0 d (by simp)
    cases rest with
    | nil =>
      intro t h hng
      simp only [selTerms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact absurd hng (by simp)
      · rw [hd0]; exact fun _ => rfl
    | cons f2 r =>
      intro t h hng
      obtain ⟨t0, ht0, hmem⟩ := List.mem_flatMap.mp h
      rcases mem_cons_two hmem with rfl | rfl
      · exact fun k => mulC_of_zero_coeffs d.f t0.fst
          (ih (fun d2 hd2 => hg0 d2 (by simp [hd2])) t0 ht0 hng) k
      · rw [hd0]; exact fun _ => rfl

/-- 全 f 选择的宇称 = 长度奇偶。 -/
theorem selTerms_allF_parity (ds : List ParityData) :
    ∀ t ∈ selTerms ds, t.2.2 = true → t.2.1 = (ds.length % 2 == 1) := by
  induction ds with
  | nil => intro t h; simp [selTerms] at h
  | cons d rest ih =>
    cases rest with
    | nil =>
      intro t h hallF
      simp only [selTerms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rfl
      · exact absurd hallF (by simp)
    | cons f2 r =>
      intro t h hallF
      obtain ⟨t0, ht0, hmem⟩ := List.mem_flatMap.mp h
      rcases mem_cons_two hmem with rfl | rfl
      · rw [ih t0 ht0 hallF, Bool.true_xor,
          ← bool_parity_succ (f2 :: r).length]
        rfl
      · exact absurd hallF (by simp)

/-- **选择展开定理**：全和乘积系数 = 2ⁿ 选择项系数之和。 -/
theorem prod_expansion (ds : List ParityData) (hne : ds ≠ []) : ∀ k,
    (prodSums ds).c k = sumL ((selTerms ds).map (fun t => t.1.c k)) := by
  induction ds with
  | nil => exact absurd rfl hne
  | cons d rest ih =>
    intro k
    cases rest with
    | nil =>
      show (d.f + d.g).c k = sumL ([(d.f, true, true), (d.g, false, false)].map
        (fun t => t.1.c k))
      simp only [addFC_c, List.map_cons, List.map_nil, sumL_cons, sumL_nil,
        Int.add_zero]
    | cons f2 r =>
      have step1 : (prodSums (d :: f2 :: r)).c k =
          mulC d.f (prodSums (f2 :: r)) k + mulC d.g (prodSums (f2 :: r)) k := by
        show mulC (d.f + d.g) (prodSums (f2 :: r)) k = _
        rw [mulC_left_distrib_disj _ _ _ k d.disj_l d.disj_r]
      rw [step1]
      have fpart : mulC d.f (prodSums (f2 :: r)) k =
          sumL ((selTerms (f2 :: r)).map (fun t => (d.f * t.1).c k)) := by
        show sumL (d.f.supp.map (fun p => d.f.c p * (prodSums (f2 :: r)).c (subP k p))) = _
        have ih2 := ih (by simp)
        rw [sumL_map_distrib (fun p _ => by rw [ih2])]
        rw [sumL_fubini (l1 := d.f.supp) (l2 := selTerms (f2 :: r))
          (fun p => d.f.c p) (fun p t => t.1.c (subP k p))]
        rfl
      have gpart : mulC d.g (prodSums (f2 :: r)) k =
          sumL ((selTerms (f2 :: r)).map (fun t => (d.g * t.1).c k)) := by
        show sumL (d.g.supp.map (fun p => d.g.c p * (prodSums (f2 :: r)).c (subP k p))) = _
        have ih2 := ih (by simp)
        rw [sumL_map_distrib (fun p _ => by rw [ih2])]
        rw [sumL_fubini (l1 := d.g.supp) (l2 := selTerms (f2 :: r))
          (fun p => d.g.c p) (fun p t => t.1.c (subP k p))]
        rfl
      rw [fpart, gpart]
      rw [sumL_two_maps_flatMap (l := selTerms (f2 :: r))
        (fun t => d.f * t.1) (fun t => d.g * t.1) k]
      rw [sumL_flatMap_pair_comm (l := selTerms (f2 :: r))
        (fun t => d.f * t.fst) (fun t => d.g * t.fst)
        (fun t => (true ^^ t.snd.fst, t.snd.snd))
        (fun t => (false ^^ t.snd.fst, false)) k]
      rfl

/-! ## 主定理 -/

/-- **T3 主定理 1（因子化结构）**：S₄ 型乘积的零模系数
= Σ 偶宇称存活项（奇宇称项结构性为零）。
解析侧：|存活项| ≤ C·‖ω‖∞⁴·‖ω_e‖∞（每个存活项含 ≥1 个 ω_e 因子）。 -/
theorem S4_factorize_structure (ds : List ParityData) (hne : ds ≠ []) :
    (prodSums ds).c (0, 0, 0) =
    sumL (((selTerms ds).filter (fun t => t.2.1 == false)).map
      (fun t => t.1.c (0, 0, 0))) := by
  rw [prod_expansion ds hne (0, 0, 0)]
  rw [sumL_filter_split (l := selTerms ds) (fun t => t.2.1 == false)
    (fun t => t.1.c (0, 0, 0))]
  have hB : sumL (((selTerms ds).filter (fun v => !((v.2.1 == false)))).map
      (fun t => t.1.c (0, 0, 0))) = 0 := by
    refine sumL_eq_zero (fun x hx => ?_)
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    obtain ⟨hmem, hflt⟩ := List.mem_filter.mp ht
    have htt : t.2.1 ≠ false := by
      intro hf; rw [hf] at hflt; exact Bool.noConfusion hflt
    cases h : t.2.1 with
    | true => exact selTerm_odd_zero ds hmem h
    | false => exact absurd h htt
  rw [hB, Int.add_zero]

/-- **T3 主定理 2（定理 1 因子化重推导）**：长度为奇（S₄ 应用 n=5）、
全部偶部为零（ω_e ≡ 0，纯 Λ_o 数据）⇒ 乘积零模系数为零（S₄ = 0）。 -/
theorem S4_zero_of_even_zero (ds : List ParityData) (hne : ds ≠ [])
    (hlen : ds.length % 2 = 1) (hg0 : ∀ d ∈ ds, d.g = 0) :
    zeroMode (prodSums ds) = 0 := by
  show (prodSums ds).c (0, 0, 0) = 0
  rw [prod_expansion ds hne (0, 0, 0)]
  refine sumL_eq_zero (fun x hx => ?_)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  cases hallF : t.2.2 with
  | true =>
      have hp := selTerms_allF_parity ds t ht hallF
      rw [hlen] at hp
      have : t.2.1 = true := by rw [hp]; rfl
      exact selTerm_odd_zero ds ht this
  | false => exact selTerms_notAllF_zero ds hg0 t ht hallF _

end LambdaAll
