# Book Ramsey numbers · 书图 Ramsey 数

## V1 computational proof

The author-review manuscript derives **R(B₃,B₁₀) = 25** from the previously known order-24 witness and an exhaustive exclusion at order 25. It is independent of the ongoing Lean formalization. [Manuscript](publication/v1/paper.pdf) · [Audit](publication/v1/audit-report.md) · [Replay instructions](publication/v1/reproducibility.md) · [Results](publication/v1/computational-results.csv)

Run `python publication/v1/check_witness.py` for the lower bound. The order-25 proof uses the separate archive `order25-evidence.zip` and the V1 formula-rebuild supplement. Both are included in the offline reviewer kit. The following original checkpoint describes the independent order-26 result.

We study red/blue edge colourings that avoid a red book with 3 pages and a blue book with 10 pages. An independently checked integer certificate excludes **every colouring on 26 vertices**. Together with the published 24-vertex witness this gives **25 ≤ R(B₃,B₁₀) ≤ 26**. The global upper bound is computer-assisted. The Lean kernel has separately checked the lower-bound witness and the general book criterion.

## Reproduce the upper bound

Use standard Python 3.10 or newer in this directory, with assertions enabled:

```sh
python verification/check_dual.py certificates/order26.json
```

Expected output: 104 rows, 32,768 labelled graphs, 156 classes, least integer column sum 1,039,925,848. The proof that the inequalities apply to all colourings is in [results/proof.md](results/proof.md). The English proof is in [paper/book-ramsey.tex](paper/book-ramsey.tex). The independent checker does not import the coefficient generator or require an LP solver.

## 验证与复现

- 通用构造：`python verifier.py certificates/seed24.json --red 3 --blue 10`。输入含整数 n 及无重复的红边列表；合法图退出 0，违规图退出 1。
- Python/C++ 逐脊对照：在有 NetworkX、NumPy 和 g++ 的 Python 环境运行 `python experiments/reproduce.py`。C++ 程序支持多段 64 位邻接行。标准输入第一行 n m s t，后接 m 条无向红边。
- 双块枚举、固定种子延拓与 25 点五块搜索分别运行 `python -c "from experiments.blocks import run; run()"`、`python -c "from experiments.extend import run; run()"` 和 `python -c "from experiments.five import run; run()"`。从仓库根目录运行。双块枚举与五块搜索可从同目录的分片或种子检查点继续。完整结果与运行提交见 [RESEARCH_LOG.md](RESEARCH_LOG.md)。
- Lean 4.33.1 与固定 Mathlib 提交：进入 `lean` 后运行 `lake build`。公理审计见 [verification/lean-audit.md](verification/lean-audit.md)。
- 当前证据和开放问题见 [STATUS.md](STATUS.md)。来源、引理依赖和后续路线分别见 [LITERATURE.md](LITERATURE.md)、[THEOREM_DAG.md](THEOREM_DAG.md)、[RESEARCH_PLAN.md](RESEARCH_PLAN.md)。

The published endpoints were checked against [Leaps in Bounds](https://leapsinbounds.org/constants/book-ramsey-3-10/) on 2026-12-09. This is a local research project. The independently checked upper bound has not been submitted to an external record service.
