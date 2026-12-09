# 用 Lean 标准库复核两个度数区间

25 点候选图中，红度为 10 的顶点数取 10–12 或 13–15 时，各有一份不可满足性证明。这个程序接收两份归档 CNF 和 LRAT。图论约束到 CNF 的对应关系见运行 `c43077b2-d652-4ca2-bab6-50e84e1c6363` 的重建记录。

驱动按原次序读入每条子句，将 DIMACS 变量 $i$ 转为 Lean 的自然数变量 $i-1$，分别保留正负号。检查结束后，Python 将 Lean 标准库 `CNF.dimacs` 输出的文件与原输入逐字节比较。原始公式和证明的 SHA-256 都要与独立重建记录吻合。

Lean 4.36.0 标准库的 `LRAT.parseLRATProof` 读取二进制证明，`LRAT.check` 对解析出的公式和推导求值。Lean 内核已检查通用定理 `Std.Tactic.BVDecide.LRAT.check_sound`，该定理断言检查器返回 `true` 即蕴含公式不可满足。针对这两份归档文件的布尔判定使用原生编译执行。

运行使用本地已安装的 Lean 4.36.0，将结果写入新目录。在本提交的源码目录执行以下命令。若 Lean 安装在其他位置，可传入 `--lean` 和实际可执行文件的路径。

```sh
python -m verification.lean_lrat_ranges THEORY_CERTIFICATES_DIR NEW_OUTPUT_DIR
```

五项对照分别检查矛盾单位子句、有正负号的传播链、可满足公式、缺少冲突提示，以及被截断的二进制整数。输出清单保存编译器版本、可靠性定理的公理依赖、公式哈希、证明哈希、加法步数和对应的空子句数。
