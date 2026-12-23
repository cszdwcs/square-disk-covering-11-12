# Eleven congruent disks covering the unit square

[Final11.lean](Final11.lean) proves the exact minimum radius for eleven closed disks. The definitions of squared Euclidean distance, the closed unit square and coverage appear in [Base.lean](Base.lean). Competitor centers range over the entire plane.

## Main declarations

In namespace `Square11.Root`, `solution11` proves
```lean
Cover configuration11 rho11 ∧
  ∀ (c : Fin 11 → ℝ × ℝ) (r : ℝ), Cover c r → rho11 ≤ r
```
The exact number `rho11` is the positive square root of coordinate 9 (indexed from zero) of the unique solution to the rational polynomial system `sysF` within the specified closed box. [System18.lean](System18.lean) defines the system and the rational center `z0`. The box has radius 10⁻⁸ in the maximum norm. [Isolate.lean](Isolate.lean) proves uniqueness within this box. This concerns the 18 coordinates of the auxiliary system. The main theorem does not assert that every optimal geometric configuration is congruent.

The independent rational enclosure in `interval11` is

    0.21251601649318384587012283980984442377 < rho11
    rho11 ≤ 0.21251601649318384587012283980984442378

## Replay

Use Lean 4.19.0 with Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` and Python 3.12. In an environment where `lean` and the Mathlib libraries are available, run the following in this directory. A matching Mathlib project's `lake env` can provide the library search path.

```sh
python replay.py 2
```

The integer is the worker count. The script compiles the dependency graph from source, including the finite certificates. It prints the axiom reports from Verified.lean and Final11.lean. The only dependencies reported for the main declarations are `propext`, `Classical.choice` and `Quot.sound`. No numerical solver or external graph catalogue is needed. Certificate computations use Lean kernel reduction.

## Proof outline

1. [Last.lean](Last.lean) formalizes the reduction of a continuous cover to a finite diagram. [FaceBudget.lean](FaceBudget.lean) extracts the boundary chains, internal events and incidence conditions.
2. [Advance.lean](Advance.lean) and [Tree.lean](Tree.lean) prove that branching on an edge with one remaining incidence and naming the next unused vertex preserve completeness. [Checked.lean](Checked.lean) connects the integer checker to this search. [Verified.lean](Verified.lean) discharges the boundary reduction and proves the rational enclosure.
3. [Root18.lean](Root18.lean) proves existence via a contraction of a compact box. The polynomial expansion and inverse identities use rational coefficients. [DualExact.lean](DualExact.lean) derives the exact supporting forces. [Exact.lean](Exact.lean) applies the lower bound to arbitrary competing configurations.
4. [Region.lean](Region.lean) verifies coverage of a quarter square by cancellation of oriented edge crossings. [Reflect.lean](Reflect.lean) constructs the full cover. The upper and lower bounds use the same number.

## 中文说明

[总定理](Final11.lean)证明任意 11 个等半径闭圆盘覆盖单位正方形时，半径至少为 `rho11`，并给出达到该值的构型。竞争圆心允许位于整个实平面。半径由一组有理系数多项式在指定闭盒中的唯一根精确定义，另有宽度为 10⁻³⁸ 的有理区间。辅助系统的根在盒中唯一与所有最优构型的分类是两个命题。这里证明的是最小半径及其可达性。

在上文指定的 Lean 和 Mathlib 环境中运行 `python replay.py 2`。脚本会从源码编译全部依赖和证书。核心定理包括 [missing_empty](Verified.lean)、[isolated](Isolate.lean)、[optimal11 和 interval11](Final11.lean)。复验无需运行图搜索生成器或浮点求解器。
