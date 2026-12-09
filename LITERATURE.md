# 文献与公开记录

核查日期 2026-12-09。Leaps in Bounds 的 B₃/B₁₀ 专页列出下界 25（显式见证）和上界 27（Lean）。源码快照 c2724eb8fa1b789ef527ea6d63f2f6263e5739d9。核查范围为该项目和以下公开论文，尚不足以断言全球学术优先权。

- [问题主页](https://leapsinbounds.org/constants/book-ramsey-3-10/)。himin397 于 12 月 1 日登记的 24 点双循环块构造也避开红 B₂。下界还可由书图包含关系推出。
- [上界证明原文](https://github.com/daniel-munro/leaps-in-bounds/blob/c2724eb8fa1b789ef527ea6d63f2f6263e5739d9/formal/LeapsInBounds/Proofs/BookRamsey310.lean)。12 月 8 日公布的 Varfolomeev 证明以 n=27、红蓝容量 2 和 9、参考度 12、三角权下限 4、预算乘数 4 实例化加权三角形准则。对该准则，β(d)=71d−416−3d²，逐度所需差额为 8d−8β(d)−6d max(0,12−d)，须 ≥1。可直接依 d≤12 与 d≥13 分段配方核验。公开历史将此前的 28 归于 Rousseau–Sheehan (1978)。本项目也用独立的六点计数证书复现 27。
- [Wesley, Lower Bounds for Book Ramsey Numbers](https://arxiv.org/abs/2410.03625)。表 1 的 R(B₂,B₁₀)=25 蕴含目标下界；定理 4 列出此较小参数的 5 种临界图。双块构造、SAT/IP 方法和小参数临界图枚举值得对照。
- [Lidický 等，计算 Ramsey 数下界](https://arxiv.org/abs/2407.07285)。原文使用局部搜索、由小到大的扩展和多循环图枚举。这样的受限搜索可给见证或图族排除，单独不足以证明大范围的一般上界。
- [提交证据规范](https://github.com/daniel-munro/leaps-in-bounds/blob/c2724eb8fa1b789ef527ea6d63f2f6263e5739d9/certificates/README.md)。26 上界的内部复核材料包含整数权重、假设、证明和独立检查器；将其改写成平台认可的 Lean 上界声明仍待完成。

已在本地 Lean 4.33.1 中编译上述快照的上界 27。来源文件及 MIT 许可证保存在 lean/LeapsInBounds；为适配本机 Mathlib，四处条件表达式化简使用该版本的引理名。原始上界命题、图定义和假设保持一致。
