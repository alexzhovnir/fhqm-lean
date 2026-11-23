# Соответствие `core.tex` ↔ Lean (этапы A и C)

Источник: `fhuft@53bb0de1:1PAPERS/FHQM/core/core.tex`.
Все имена Lean — в пространстве имён `FHQM`. Проверка существования имён: `FHQMTest/PaperMap.lean`.

Замечание о группе `Lam`: замыкание бозонов и фермионов по сложению неизбежно содержит
«нефизические» нечётные целые пары, например `(1,0)`. Шаг по `n` (`nStep m = m(1,0)/m(0)`) и
постулат `MinimalStep` формулируются именно в такой точке — как и `e₁` в статье.

Статусы:
- **доказано** — теорема Lean без `sorry`, только стандартные аксиомы Lean;
- **постулат** — явная гипотеза (структура/определение `Prop`), видна в сигнатурах;
- **ложно → исправлено** — исходное утверждение опровергнуто теоремой Lean; доказана верная форма;
- **не выводится** — доказано, что утверждение не следует из формализованных посылок
  (`LogAdditive`, `MinimalStep`): построены модели, в которых они выполнены, а утверждение — нет;
- **круговое** — в нашем прочтении посылка равносильна самому выводу;
- **вне этапа A** — не формализовано (РГ, операторы, статистика).

| Утверждение `core.tex` | Lean | Статус |
|---|---|---|
| `ax:lattice` бозоны `n ≡ S (mod 2)` | `L`, `mem_L`, `L_index` | доказано (индекс 2) |
| `ax:lattice` фермионы `(ℤ+½)²` | `Fer`, `Fer_eq_shift`, `Fer_subset_Lam` | постулат (определение) |
| `ax:hom` лог-аддитивность на `A_bos ∪ A_fer` | `bos_union_fer_not_addClosed` | ложно → исправлено: область не замкнута; аксиома поставлена на группе `Lam` (`LogAdditive`) |
| `ax:hom` (исправленная) | `LogAdditive` | постулат |
| `ax:hyper` минимальная гиперболическая симметрия | `IsHyperbolic`, `MinimalEntropy`, `M0`, `M0_minimal` | определение + доказано |
| `prop:min-entropy` `\|tr\| ≥ 3`, монотонность, минимум при `t = 3` | `three_le_abs_tr`, `lamPlus_strictMonoOn`, `minimal_iff_abs_tr_three` | доказано (без конечности классов сопряжённости) |
| `ax:hyper` собственные числа `φ^{±2}` | `lamPlus_three`, `lam_of_minimal`, `lam_eigen`, `M0_eigenvector` | доказано |
| `ax:sstep` шаг по `S` = `√π` | `SStepNormalization`, `sStep_eq` | постулат (эквивалентные формы: `HeatStep π`, `GaussianModes 1`; из остальных постулатов не следует — `sStep_not_determined`) |
| `ax:rg`, `th:RG`, `prop:cohom`, пороги | — | вне этапа A |
| `ax:massless`, `th:operator`, приложение B | — | вне этапа A |
| `th:exp` гомоморфизм ⇒ экспоненциальная форма | `LogAdditive.exp_form`, `LogAdditive.exp_form_unique`, `LogAdditive.of_rep` | доказано (на `Lam`, вещественные степени) |
| `lem:units` совместимость с `M` ⇒ `u` — единица `K_t` | `HyperbolicCompatible` (входит в `MinimalStep`) | постулат (в статье нет доказательства); в главной теореме используется в составе `MinimalStep` |
| `th:phi` минимальная энтропия ⇒ `u = φ` | `phi_le_of_unit`, `unit_pos_eq_zpow`, `eq_phi_of_minimalStep` | доказано (элементарно, без теоремы Дирихле) |
| Принцип минимального шага (`subsec:min-step`) | `MinimalStep`, `minimalStep_phi` | постулат |
| `def:S-scale` шкала `S` как спектральный шаг | `SStepNormalization` | постулат (то же, что `ax:sstep`) |
| `lem:theta` тождество Якоби `θ(t) = t^{−d/2} θ(1/t)` | `thetaR_jacobi` | доказано (`d = 1`) |
| `def:appC-theta`, `th:pi` (первая часть): `K(t) = (4πt)^{−d/2} Σ e^{−‖n‖²/(4t)}` | `heatTrace_poisson` | доказано (`d = 1`, окружность `ℝ/ℤ`) |
| `lem:appC-leading` ведущий множитель `(4πt)^{−d/2}(1 + O(e^{−c/t}))` | `heatTrace_leading`, `tendsto_heatTrace_leading` | доказано (`d = 1`) с явным остатком, `c = 1/4`; «универсальность по метрике» — вне |
| `th:pi` «при `ax:sstep` неизбежно `v = π`» | `sStep_eq` | доказано, но тривиально: это сама аксиома |
| `lem:theta` «следовательно, нормировка единственна и приводит к `v = π`» | `heatStep_consistent`, `sStep_not_determined` | не выводится: для любого `c > 0` остальные формализованные постулаты совместны с шагом `√c` |
| `th:appC-unique` правило «`S ↦ S+1` ↔ `t ↦ t/π`» | `HeatStep`, `heatStep_iff`, `heatStep_pi_iff`, `heatLead_rescale` | круговое: правило сформулировано в статье неформально; в нашем прочтении (`HeatStep`: отношение масс за шаг = отношение ведущих множителей, `d = 1`) правило с константой `c` равносильно «шаг = `√c`», а при `c = π` — аксиоме `ax:sstep`. На `d`-торе то же правило даёт `c^{d/2}` (`heatLead_rescale_pow`), то есть зависит от `d` |
| `th:appC-unique` «любая иная константа нарушила бы модульную эквивариантность и инвариантность `R_ij`» | `heatStep_consistent`, `residualAB_cross`, `mass_law_general` | не выводится: при любом `c > 0` остальные формализованные постулаты совместны; тождество Якоби в форме `thetaR_jacobi` константу `c` не содержит; алгебра `R_ij` верна для любых оснований; закон с шагом `√c` есть `m₀·φⁿ·c^{S/2}` |
| — «`S` считает гауссовы квадратуры веса `α`» (идея: текущий `fhuft`, `FORMULAS_E8_SYMMETRIES.md` §8; здесь оформлена как постулат) | `GaussianModes`, `gaussVol_eq`, `gaussianModes_iff` | постулат; равносилен «шаг = `√(π/α)`» |
| — связь нового постулата со старым | `canonicalModes_iff` | доказано: `GaussianModes 1 ⇔ SStepNormalization` (логически эквивалентны) |
| — закон масс из нового постулата | `mass_law_of_modes`, `mass_law_of_modes_general`, `gaussianModes_consistent` | доказано: `π^{S/2}` при `α = 1`, `(π/α)^{S/2}` в общем случае |
| — что означает вес `α`: фоковское представление | `ccr`, `vacuum_overlap_of_eigen`, `vacuum_overlap_of_eigen_scaled`, `vacuum_overlap_real_quadratures`, `gaussVol_half_two`, `ccr_rescaled` | доказано: в комплексной координате `z` вес `1`, объём моды `π`; в вещественных квадратурах `q, p` вес `1/2`, объём `2π`; соотношение `[a,a†] = 1` само нормировку не фиксирует. Вывод: `α = 1` — соглашение о нормировке, а не следствие |
| — когерентные состояния и фазовый объём | `coh_annihilation`, `coh_normalized`, `vacuum_phase_volume`, `vacuum_phase_volume_eq_gaussVol` | доказано: `∫_ℂ \|⟨0\|z⟩\|² = π = gaussVol 1 2` |
| `lem:primitive` примитивность `f, g` | `f_primitive`, `g_primitive` | доказано |
| `lem:primitive` свидетель `e₁ − e₂` | `paper_primitive_witness_wrong` | ложно → исправлено (`f(e₁−e₂) = 0`; свидетель `e₁+e₃`) |
| `cor:surj-even` `q: E₈^(0) → ℤ²` сюръективно на `L` | `Bos_subset_q_D8`, `q_D8_eq` | частично: доказано только `L ⊆ q(D₈)`; образ — весь `ℤ²`, а не `L` |
| `th:e8` (1) `x ∈ E₈^(0) ⇒ n ≡ S (mod 2)` | `q_D8_not_parity` | ложно → исправлено (`(1,0,0,0,1,0,0,0) ↦ (1,0)`) |
| `th:e8` (2) `x ∈ E₈^(½) ⇒ (n,S) ∈ (ℤ+½)²` | `q_E8_integral`, `q_E8_disjoint_Fer` | ложно → исправлено (образ целый) |
| `th:e8` (3) индекс образа 2 | `q_D8_eq`, `q_E8_eq` | ложно → исправлено (`q(D₈) = q(E₈) = ℤ²`) |
| альтернатива с индексом 2 на всей `E₈` | `qAlt_D8`, `qAlt_halfE8`, `qAlt_E8` | доказано (вариант (b), для обсуждения) |
| `prop:fermicoset` образ `E₈^(½)` в `(ℤ+½)²`, сдвиг `(½,½,0,…)` | `q_E8_disjoint_Fer`, `paper_shift_not_mem` | ложно → исправлено (образ целый; вектор сдвига не в `E₈`, `q = (1,0)`) |
| `prop:basis-inv` «`T ∈ SL(2,ℤ)` переставляет точки `L`», «та же подрешётка `L`» | `sl2_not_mapsTo_L`, `sl2_mapsTo_L_iff` | ложно → исправлено (критерий: `T₀₀+T₀₁−T₁₀−T₁₁` чётно). Утверждение «образ не меняется» формально верно, но лишь потому, что образ `q` — весь `ℤ²` |
| `def:gauge-shift`, `cor:gauge-inv` | `SectorModel.shiftRef`, `shiftRef_logMass` | доказано |
| `th:gauge-equiv` линейная часть `T ∈ SL(2,ℤ)` | `sl2_not_absorbable` | ложно → исправлено (верно только для сдвигов) |
| `lem:scheme` смена схемы | `scheme_change` | доказано |
| `prop:inv` (1)–(3) инварианты `R_ij` | `residual_same_sector`, `residual_cross`, `residual_cocycle` | доказано (при фиксированном `μ`) без замены базиса |
| `prop:inv` (1) «независимо от … замены базиса `T ∈ SL(2,ℤ)`» | `residual_not_sl2_invariant` | ложно → исправлено (`R₀₁` становится `−2 log φ`) |
| `subsec:calib-refs` формулы калибровки | `calib_unique`, `calib_C`, `calibC` | доказано; заявленная инвариантность относительно `T ∈ SL(2,ℤ)` ложна (`residual_not_sl2_invariant`, `sl2_not_absorbable`) |
| Следствие «Согласованность кросс-проверок» | `calibC_eq_iff` | доказано |
| `lem:no-alt`, `th:unique` единственность | `mass_law_unique` | доказано (с точностью до `m₀`) |
| «Закон квантования масс» | `mass_law`, `mass_law_bos`, `mass_law_fer` | доказано из постулатов |
| Совместность постулатов | `postulates_consistent` | доказано |
| `prop:mass-lagr`, `th:sm-yukawa`, `th:resid-characterization`, статистика, кросс-масштабный тест | — | вне этапа A |
| Приложение A (`lem:app…`, `prop:appA-pairs`) | — | вне этапа A |
