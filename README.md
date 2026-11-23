# fhqm-lean

Машинно-проверенная формализация математического ядра теории FHQM
(фрактально-гармоническое квантование масс) в Lean 4 + Mathlib.

Источник: `core.tex` из первой версии теории (`fhuft@53bb0de1:1PAPERS/FHQM/core/core.tex`).

**Этап A (этот репозиторий сейчас):** всё, что названо теоремой, доказано полностью —
без `sorry`, без собственных `axiom`, только стандартные аксиомы Lean
(`propext`, `Classical.choice`, `Quot.sound`). Физические допущения — явные гипотезы,
видимые в сигнатурах теорем.

## Главный результат

```lean
theorem FHQM.mass_law (h : LogAdditive m) (hs : SStepNormalization m)
    (hu : MinimalStep (nStep m)) :
    ∀ x ∈ Lam, m x = m 0 * phi ^ (x.1 : ℝ) * Real.pi ^ ((x.2 : ℝ) / 2)
```

`m(n,S) = m₀ · φⁿ · π^{S/2}` для бозонов и фермионов, единственность с точностью до `m₀`
(`mass_law_unique`), совместность постулатов (`postulates_consistent`).
Значение `φ` **выводится** (минимальная энтропия гиперболического `M ∈ SL(2,ℤ)` ⇒ `tr = 3` ⇒
`λ₊ = φ²` ⇒ минимальная единица `ℤ[φ]` больше 1 равна `φ`), а не постулируется.

## Постулаты (явные гипотезы)

| Lean | `core.tex` | Смысл |
|---|---|---|
| `LogAdditive` | `ax:hom` | `m(x+y)·m(0) = m(x)·m(y)` на группе `Λ = ℤ² ∪ ((½,½)+ℤ²)` |
| `SStepNormalization` | `ax:sstep` | шаг по `S` умножает массу на `√π` (вывод — этап C) |
| `MinimalStep` | `subsec:min-step`, `lem:units` | шаг по `n` — минимальная единица `> 1` кольца `ℤ[λ₊(M)]` |

`MinimalStep` включает постулат `lem:units` (`HyperbolicCompatible`: `u` — единица `ℤ[λ₊(M)]`)
и добавляет к нему принцип минимального шага.

## Расхождения с `core.tex`, найденные формализацией

Каждое — теорема Lean (контрпример или точный критерий):

1. `lem:primitive`: свидетель `e₁ − e₂` неверен, `f(e₁−e₂) = 0` (`paper_primitive_witness_wrong`).
2. `th:e8` (1): `(1,0,0,0,1,0,0,0) ∈ D₈` даёт нечётную пару `(1,0)` (`q_D8_not_parity`).
3. `th:e8` (2): образ полуцелой части `E₈` целый, не `(ℤ+½)²` (`q_E8_integral`, `q_E8_disjoint_Fer`).
4. `th:e8` (3): образ `q` — весь `ℤ²`, а не подрешётка `L` индекса 2 (`q_D8_eq`, `q_E8_eq`);
   то же опровергает `cor:surj-even` в части «образ равен `L`» (верно лишь `L ⊆ q(D₈)`).
   Индекс 2 на всей `E₈` даёт пара `(x₁+x₂, x₁−x₂)` (`qAlt_*`, модуль `E8Alt`).
5. `prop:fermicoset`: `(½,½,0,…,0) ∉ E₈`, и `q` от него `(1,0)` (`paper_shift_not_mem`).
6. `ax:hom`: `A_bos ∪ A_fer` не замкнуто по сложению (`bos_union_fer_not_addClosed`).
7. `prop:basis-inv`: шаг «`T ∈ SL(2,ℤ)` переставляет точки `L`» ложен (`sl2_not_mapsTo_L`;
   критерий `sl2_mapsTo_L_iff`).
8. `th:gauge-equiv`: замена базиса `T ∈ SL(2,ℤ)` не поглощается перекалибровкой `m₀, C_σ`
   (`sl2_not_absorbable`); поглощаются только сдвиги (`shiftRef_logMass`).
   По той же причине ложна инвариантность `R_ij` и формул калибровки относительно `T`
   (`prop:inv` (1), `subsec:calib-refs`; `residual_not_sl2_invariant`).
9. `lem:units`: доказательства в статье нет — в Lean это постулат.

Полная таблица «утверждение статьи → имя Lean → статус»: [`docs/PAPER_MAP.md`](docs/PAPER_MAP.md).

## Структура

| Модуль | Содержание |
|---|---|
| `FHQM/Basic.lean` | `phi` |
| `FHQM/Lattice.lean` | `L`, `Lam`, `Bos`, `Fer`, действие `SL(2,ℤ)` |
| `FHQM/MassFunctional.lean` | лог-аддитивность ⇒ экспоненциальная форма |
| `FHQM/Hyperbolic.lean` | гиперболические `SL(2,ℤ)`, минимальная энтропия ⇒ `λ₊ = φ²` |
| `FHQM/GoldenUnits.lean` | единицы `ℤ[φ]`, `u = φ` |
| `FHQM/E8.lean`, `FHQM/E8Alt.lean` | проекции `E₈` |
| `FHQM/Gauge.lean` | секторы, калибровка, инварианты `R_ij` |
| `FHQM/Uniqueness.lean`, `FHQM/MainTheorem.lean` | закон масс, единственность, совместность |
| `FHQMTest/*` | тесты: формулировки теорем + `#print axioms` для ключевых результатов |

## Сборка

```bash
# Lean v4.36.0 через elan, Mathlib v4.36.0
lake exe cache get
lake build
bash scripts/check_forbidden.sh   # нет sorry/admit/axiom/native_decide
```

CI (GitHub Actions) выполняет то же самое на каждый push.

## Дальше: этап C

Вывод множителя `π` из ядра тепла на торе (тождество Якоби/Пуассона для тета-функции),
чтобы заменить постулат `SStepNormalization` теоремой — насколько позволяет логика статьи.
