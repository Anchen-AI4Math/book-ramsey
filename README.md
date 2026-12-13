# Book Ramsey numbers · 书图 Ramsey 数

[![DOI (all versions)](https://zenodo.org/badge/DOI/10.5281/zenodo.25012801.svg)](https://doi.org/10.5281/zenodo.25012801)

**[Lean 4.36.0 压缩版证明 · Lean proof](https://github.com/Anchen-AI4Math/book-ramsey/tree/16ef84dd95b4cbc7cc7a1843e0a4fbdca74ca4f3)** · [精确值定理](https://github.com/Anchen-AI4Math/book-ramsey/blob/16ef84dd95b4cbc7cc7a1843e0a4fbdca74ca4f3/RamseyExact.lean) · [下载源码 ZIP](https://github.com/Anchen-AI4Math/book-ramsey/archive/16ef84dd95b4cbc7cc7a1843e0a4fbdca74ca4f3.zip) · [Palomar 机械预检](https://github.com/Anchen-AI4Math/book-ramsey/actions/runs/49063866287)

作者已在 Linux AArch64 上从零项目编译产物构建 Lean 4.36.0 版本，使用固定版本的 Mathlib 缓存。精确值定理、上下界命题匹配和公理审计均通过。Palomar 预检和正式认证是两个独立步骤，目前尚未取得第三方认证。

<details>
<summary>复现 Lean 4.36.0 检查 · Reproduce the author checks</summary>

Download the ZIP above and start in the extracted directory containing `lean-toolchain`. The project build took about two hours with 12 Lean threads and cached dependencies. The audit took another 108 seconds. Use a fresh checkout for each toolchain.

```bash
set -e
lake exe cache get
LEAN_NUM_THREADS=12 lake build Challenge Solution
export LEAN_NUM_THREADS=1
lake env lean StatementMatch.lean
lake env lean AuditRamseyExact.lean
lake env leanchecker RamseyExact
lake env leanchecker Solution
lake env lean --run ExactDependencies.lean
lake env lean --run Check.lean
lake env lean -s65536 Compact109Rejects.lean
```

The two deliberate placeholders in [Challenge.lean](https://github.com/Anchen-AI4Math/book-ramsey/blob/16ef84dd95b4cbc7cc7a1843e0a4fbdca74ca4f3/Challenge.lean) belong to the independent specification. [Solution.lean](https://github.com/Anchen-AI4Math/book-ramsey/blob/16ef84dd95b4cbc7cc7a1843e0a4fbdca74ca4f3/Solution.lean) imports the proof separately. Check that `BookRamsey.ramsey_3_10` has type `Ramsey 3 10 = 25`, both review statements match and only `propext`, `Classical.choice` and `Quot.sound` occur as axioms. Independent certification is pending.

</details>

**[Lean 4.33.1 证明与复现指南 · Lean proof and reproduction](https://github.com/Anchen-AI4Math/book-ramsey/tree/b2cd642646c5e1f86819aacd60e81bf506b7e814)** · [精确值定理](https://github.com/Anchen-AI4Math/book-ramsey/blob/b2cd642646c5e1f86819aacd60e81bf506b7e814/RamseyExact.lean) · [下载源码 ZIP](https://github.com/Anchen-AI4Math/book-ramsey/archive/b2cd642646c5e1f86819aacd60e81bf506b7e814.zip)

[论文 v2](https://doi.org/10.5281/zenodo.25126662) 补充了完整的 Lean 形式化与可迁移的证明方法。论文 v1 给出 **R(B₃,B₁₀) = 25** 的计算机辅助证明。后续 Lean 证明已覆盖 24 点下界和 25 点上界。点击上方链接即可打开固定源码，解压后在包含 `RamseyExact.lean` 的目录中按指南运行。下列源码规模按 Lean 4.33.1 版本统计。该版本包含 109、111 和 112 边的压缩证书。精确值定理的本地依赖共 1,127 个 Lean 文件，按 LF 计 10,430,364 字节。

The [compact Lean snapshot](https://github.com/Anchen-AI4Math/book-ramsey/tree/b2cd642646c5e1f86819aacd60e81bf506b7e814) proves both bounds. The current proof reconstructs the 111-edge triangle certificates and the 112-edge index from compact hints. [The snapshot cited in v2](https://github.com/Anchen-AI4Math/book-ramsey/tree/068ff6645bf2dc1f4b52623711766e7d8211fe8a) remains available. The Lean 4.33.1 snapshot passed incremental author checks with previously built imports. Independent verification is pending. The v1 computational evidence remains available below.

- **论文与引用：** [Zenodo v2 DOI（最新版）](https://doi.org/10.5281/zenodo.25126662) · [Zenodo v1 DOI](https://doi.org/10.5281/zenodo.25012802) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.book-ramsey-number-three-ten) · [v1 PDF](publication/v1/paper.pdf) · [CITATION.cff](CITATION.cff)
- **25 点证书：** [v1-proof-data](https://github.com/Anchen-AI4Math/book-ramsey/releases/tag/v1-proof-data) · [离线复现步骤](publication/v1/reproducibility.md) · [分类结果表](publication/v1/computational-results.csv)
- **证明范围与核查：** [v1 状态](STATUS.md) · [v1 审计报告](publication/v1/audit-report.md) · [AI 使用披露](publication/v1/ai-assistance.md)

## 复现 v1

- **24 点下界：** 从仓库根目录运行 `python publication/v1/check_witness.py`。
- **25 点上界：** 下载 [证据包](https://github.com/Anchen-AI4Math/book-ramsey/releases/tag/v1-proof-data)，按[复现说明](publication/v1/reproducibility.md)校验 SHA-256，重建指定的 CNF 并运行 `python replay.py all`。复核使用现成证书，不重新求解 SAT。
- **v1 的早期 Lean 核查：** 进入 `lean` 运行 `lake build`。见[公理审计](verification/lean-audit.md)，其范围不是 v1 的全部上界证明。

## 独立的 26 点上界（历史检查点）

运行 `python verification/check_dual.py certificates/order26.json`（Python 3.10+，启用断言）。预期为 104 行、32,768 个带标号图、156 类、最小整数列和 1,039,925,848。[数学推导](results/proof.md) · [英文稿](paper/book-ramsey.tex)。这不是 25 点证书的运行命令。

## 研究记录

[研究日志](RESEARCH_LOG.md) · [文献](LITERATURE.md) · [定理依赖](THEOREM_DAG.md) · [研究计划](RESEARCH_PLAN.md)。这些文件保留早期搜索和旧检查点。
