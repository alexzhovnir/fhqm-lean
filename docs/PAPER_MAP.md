# Соответствие `core.tex` ↔ Lean (этап A)

Источник: `fhuft@53bb0de1:1PAPERS/FHQM/core/core.tex`.
Все имена Lean — в пространстве имён `FHQM`. Проверка существования имён: `FHQMTest/PaperMap.lean`.

Статусы:
- **доказано** — теорема Lean без `sorry`, только стандартные аксиомы Lean;
- **постулат** — явная гипотеза (структура/определение `Prop`), видна в сигнатурах;
- **ложно → исправлено** — исходное утверждение опровергнуто теоремой Lean; доказана верная форма;
- **вне этапа A** — не формализовано (РГ, операторы, статистика, тета-функция — этап C).

| Утверждение `core.tex` | Lean | Статус |
|---|---|---|
| `ax:lattice` бозоны `n ≡ S (mod 2)` | `L`, `mem_L`, `L_index` | доказано (индекс 2) |
| `ax:lattice` фермионы `(ℤ+½)²` | `Fer`, `Fer_eq_shift`, `Fer_subset_Lam` | постулат (определение) |
| `ax:hom` лог-аддитивность на `A_bos ∪ A_fer` | `bos_union_fer_not_addClosed` | ложно → исправлено: область не замкнута; аксиома поставлена на группе `Lam` (`LogAdditive`) |
| `ax:hom` (исправленная) | `LogAdditive` | постулат |
| `ax:hyper` минимальная гиперболическая симметрия | `IsHyperbolic`, `MinimalEntropy`, `M0`, `M0_minimal` | определение + доказано |
| `prop:min-entropy` `\|tr\| ≥ 3`, монотонность, минимум при `t = 3` | `three_le_abs_tr`, `lamPlus_strictMonoOn`, `minimal_iff_abs_tr_three` | доказано (без конечности классов сопряжённости) |
| `ax:hyper` собственные числа `φ^{±2}` | `lamPlus_three`, `lam_of_minimal`, `lam_eigen`, `M0_eigenvector` | доказано |
| `ax:sstep` шаг по `S` = `√π` | `SStepNormalization`, `sStep_eq` | постулат |
| `ax:rg`, `th:RG`, `prop:cohom`, пороги | — | вне этапа A |
| `ax:massless`, `th:operator`, приложение B | — | вне этапа A |
| `th:exp` гомоморфизм ⇒ экспоненциальная форма | `LogAdditive.exp_form`, `LogAdditive.exp_form_unique`, `LogAdditive.of_rep` | доказано (на `Lam`, вещественные степени) |
| `lem:units` совместимость с `M` ⇒ `u` — единица `K_t` | `HyperbolicCompatible` | постулат (в статье нет доказательства) |
| `th:phi` минимальная энтропия ⇒ `u = φ` | `phi_le_of_unit`, `unit_pos_eq_zpow`, `eq_phi_of_minimalStep` | доказано (элементарно, без теоремы Дирихле) |
| Принцип минимального шага (`subsec:min-step`) | `MinimalStep`, `minimalStep_phi` | постулат |
| `def:S-scale`, `lem:theta`, `th:pi`, приложение C | — | вне этапа A (этап C) |
| `lem:primitive` примитивность `f, g` | `f_primitive`, `g_primitive` | доказано |
| `lem:primitive` свидетель `e₁ − e₂` | `paper_primitive_witness_wrong` | ложно → исправлено (`f(e₁−e₂) = 0`; свидетель `e₁+e₃`) |
| `cor:surj-even` все бозонные пары в образе `D₈` | `Bos_subset_q_D8` | доказано |
| `th:e8` (1) `x ∈ E₈^(0) ⇒ n ≡ S (mod 2)` | `q_D8_not_parity` | ложно → исправлено (`(1,0,0,0,1,0,0,0) ↦ (1,0)`) |
| `th:e8` (2) `x ∈ E₈^(½) ⇒ (n,S) ∈ (ℤ+½)²` | `q_E8_integral`, `q_E8_disjoint_Fer` | ложно → исправлено (образ целый) |
| `th:e8` (3) индекс образа 2 | `q_D8_eq`, `q_E8_eq` | ложно → исправлено (`q(D₈) = q(E₈) = ℤ²`) |
| альтернатива с индексом 2 на всей `E₈` | `qAlt_D8`, `qAlt_halfE8`, `qAlt_E8` | доказано (вариант (b), для обсуждения) |
| `prop:fermicoset` сдвиг `(½,½,0,…)` | `paper_shift_not_mem` | ложно → исправлено (вектор не в `E₈`, `q = (1,0)`) |
| `prop:basis-inv` `SL(2,ℤ)` переставляет `L` | `sl2_not_mapsTo_L`, `sl2_mapsTo_L_iff` | ложно → исправлено (критерий: `T₀₀+T₀₁−T₁₀−T₁₁` чётно) |
| `def:gauge-shift`, `cor:gauge-inv` | `SectorModel.shiftRef`, `shiftRef_logMass` | доказано |
| `th:gauge-equiv` линейная часть `T ∈ SL(2,ℤ)` | `sl2_not_absorbable` | ложно → исправлено (верно только для сдвигов) |
| `lem:scheme` смена схемы | `scheme_change` | доказано |
| `prop:inv` (1)–(3) инварианты `R_ij` | `residual_same_sector`, `residual_cross`, `residual_cocycle` | доказано (при фиксированном `μ`) |
| `subsec:calib-refs` формулы калибровки | `calib_unique`, `calib_C`, `calibC` | доказано |
| Следствие «Согласованность кросс-проверок» | `calibC_eq_iff` | доказано |
| `lem:no-alt`, `th:unique` единственность | `mass_law_unique` | доказано (с точностью до `m₀`) |
| «Закон квантования масс» | `mass_law`, `mass_law_bos`, `mass_law_fer` | доказано из постулатов |
| Совместность постулатов | `postulates_consistent` | доказано |
| `prop:mass-lagr`, `th:sm-yukawa`, `th:resid-characterization`, статистика, кросс-масштабный тест | — | вне этапа A |
| Приложение A (`lem:app…`, `prop:appA-pairs`) | — | вне этапа A |
