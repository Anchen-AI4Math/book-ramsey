# Lean 审计，2026-12-09

`cd lean`，`lake build`（Lean 4.33.1，Mathlib 0df444a360eaa60ab8c11dca51a86af692955474）。使用本机已有的同一提交依赖缓存，工程自身的 lake-manifest.json 已锁定依赖。BookRamsey 构建成功。

- book_iff 证明在书脊 ij 上有足够多同色公共邻居，等价于存在所需数量的不同页点。页点之间允许任意边。
- seed_simple 验证 24 行邻接掩码的对称性与零对角线；seed_caps 由 Lean 内核的 decide 验证全部边；seed_avoids 给出 ¬ Forces 3 10 24。
- `#print axioms book_iff` 与 `#print axioms seed_avoids` 均只列出 propext、Classical.choice、Quot.sound。未引入自定义公理、sorry 或 native_decide。上界 26 使用独立的 Python 整数证书，并未纳入这两个 Lean 定理。

完整工程已构建成功（3,017 个任务）。Platform.lean 在 Leaps in Bounds 的原始定义下导出了下界 25，并导入公开上界 27 的原证明。两个定理的公理审计均只列出 propext、Classical.choice、Quot.sound。SamplingIdentities.lean 已验证四根、五根系数行所需的有限和恒等式。新上界 26 的组合推导与整数正性复算仍由证明稿和独立检查器承载。
