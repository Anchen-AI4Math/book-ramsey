# Book Ramsey numbers · 书图 Ramsey 数

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25012802.svg)](https://doi.org/10.5281/zenodo.25012802)

论文 v1 给出 **R(B₃,B₁₀) = 25** 的计算机辅助证明：下界来自已发表的 24 点构造，上界通过分类与可重放证书排除所有 25 点合法染色。Lean 已检查下界构造和通用书图判据；**25 点上界尚未完成端到端 Lean 形式化**。

Preprint v1 gives a computer-assisted proof of the exact value. It pairs the previously published order-24 construction with an exhaustive exclusion at order 25. The Lean work is separate and does not yet certify the full order-25 upper bound.

- **论文与引用：** [Zenodo v1 DOI](https://doi.org/10.5281/zenodo.25012802) · [alphaXiv AI Track](https://www.alphaxiv.org/abs/2612.book-ramsey-number-three-ten) · [PDF](publication/v1/paper.pdf) · [CITATION.cff](CITATION.cff)
- **25 点证书：** [v1-proof-data](https://github.com/Anchen-AI4Math/book-ramsey/releases/tag/v1-proof-data) · [离线复现步骤](publication/v1/reproducibility.md) · [分类结果表](publication/v1/computational-results.csv)
- **证明范围与核查：** [当前状态](STATUS.md) · [v1 审计报告](publication/v1/audit-report.md) · [AI 使用披露](publication/v1/ai-assistance.md)

## 复现 v1

- **24 点下界：** 从仓库根目录运行 `python publication/v1/check_witness.py`。
- **25 点上界：** 下载 [证据包](https://github.com/Anchen-AI4Math/book-ramsey/releases/tag/v1-proof-data)，按[复现说明](publication/v1/reproducibility.md)校验 SHA-256，重建指定的 CNF 并运行 `python replay.py all`。复核使用现成证书，不重新求解 SAT。
- **Lean 核查：** 进入 `lean` 运行 `lake build`。见[公理审计](verification/lean-audit.md)，其范围不是 v1 的全部上界证明。

## 独立的 26 点上界（历史检查点）

运行 `python verification/check_dual.py certificates/order26.json`（Python 3.10+，启用断言）。预期为 104 行、32,768 个带标号图、156 类、最小整数列和 1,039,925,848。[数学推导](results/proof.md) · [英文稿](paper/book-ramsey.tex)。这不是 25 点证书的运行命令。

## 研究记录

[研究日志](RESEARCH_LOG.md) · [文献](LITERATURE.md) · [定理依赖](THEOREM_DAG.md) · [研究计划](RESEARCH_PLAN.md)。这些文件保留早期搜索和旧检查点。
