# Book Ramsey numbers · 书图 Ramsey 数

[![DOI (all versions)](https://zenodo.org/badge/DOI/10.5281/zenodo.25012801.svg)](https://doi.org/10.5281/zenodo.25012801)

**[Lean 4.33.1 证明与复现指南 · Lean proof and reproduction](https://github.com/Anchen-AI4Math/book-ramsey/tree/b2cd642646c5e1f86819aacd60e81bf506b7e814)** · [精确值定理](https://github.com/Anchen-AI4Math/book-ramsey/blob/b2cd642646c5e1f86819aacd60e81bf506b7e814/RamseyExact.lean) · [下载源码 ZIP](https://github.com/Anchen-AI4Math/book-ramsey/archive/b2cd642646c5e1f86819aacd60e81bf506b7e814.zip)

[论文 v2](https://doi.org/10.5281/zenodo.25126662) 补充了完整的 Lean 形式化与可迁移的证明方法。论文 v1 给出 **R(B₃,B₁₀) = 25** 的计算机辅助证明。后续 Lean 证明已覆盖 24 点下界和 25 点上界。点击上方链接即可打开固定源码，解压后在包含 `RamseyExact.lean` 的目录中按指南运行。当前源码包含 109、111 和 112 边的压缩证书。精确值定理的本地依赖共 1,127 个 Lean 文件，按 LF 计 10,430,364 字节。

The [compact Lean snapshot](https://github.com/Anchen-AI4Math/book-ramsey/tree/b2cd642646c5e1f86819aacd60e81bf506b7e814) proves both bounds. The current proof reconstructs the 111-edge triangle certificates and the 112-edge index from compact hints. [The snapshot cited in v2](https://github.com/Anchen-AI4Math/book-ramsey/tree/068ff6645bf2dc1f4b52623711766e7d8211fe8a) remains available. The new snapshot passed incremental author checks with previously built imports. Independent verification is pending. The v1 computational evidence remains available below.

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
