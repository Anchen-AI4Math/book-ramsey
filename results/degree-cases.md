# 25 点可行图的度数

记 δ、Δ 为红图最小度和最大度。排除已验证的度数后，**δ∈{7,8,9}，Δ∈{9,10}**。若 Δ=9，当 δ=9 时全图 9 正则，与奇数阶握手引理矛盾。

1. 23 点以上有手证 Δ≤12。见 theory/degree-twelve.md。25 点时，取一度数为 12 的根，则红邻域 H 最大度至多二，其同构类由路径与圈的长度多重集完全确定。232 类中，106 类在固定诱导图内已超页，1 类违反总容量手算不等式，125 类对所有外点附着均有非负整数加权矛盾。检查 `python -c "from verification.check_profiles import run; run()"`。所以 Δ≤11。
2. 在一个度数为 Δ 的根处分支。对于 Δ=9,10,11，分别有 70、106、156 类。对每个外点枚举其在根红邻域内的红邻集，结合跨边及外侧单色三角形预算，整数复核分别排除 53、98、156 类。数学推导和检查器见 theory/attachment-count.md 及 theory/replay_profiles.py。命令为 `python -m theory.replay_profiles theory/profile-certificates`。故 Δ≤10。Δ≤8 时 degree-weighted Goodman 必要条件 Σ(3d²−65d+336)≤0 左侧各项在 d≤8 均为正。因此最大度只有 9 或 10。此阶段分别剩 17 或 8 种候选根邻域。
3. 在排除最小度的独立论证中只使用较弱的 Δ≤11。对蓝边 uv 必有 d(u)+d(v)≥14，因为其蓝页数为 23−d(u)−d(v)+c(u,v)≤9。每个顶点有蓝邻居，所以 δ≥3；δ=11 则全图 11 正则，同样违反握手引理。
4. 指定一个最小度根 v，固定六个采样位置中的第一个为 v，其他五个位置从余下 24 点均匀有序抽取。根红度和蓝度上限分别设为 δ 和 24−δ，其他点设为 11 和 24−δ。红蓝书脊容量仍为 2 和 9。与全局证明同样构造四根乘积、五根余量行。此时标号等概率只在固定位置 0 的置换群下成立。剔除内部已有红 B₃ 或根红边数超过 δ 的六点图；这些图不可能出现。用该作用轨道的整数和检验 δ=3,4,5,6,10 的五份证书，最小列和分别为 107129528902、117317457786、20154674573、3556019832、105301910。第 6 度证书的整数余量由下列命令直接打印。

   `python verification/check_dual.py certificates/minimum-degree/3.json certificates/minimum-degree/4.json certificates/minimum-degree/5.json certificates/minimum-degree/6.json certificates/minimum-degree/10.json`。

这些限制适用于所有可行染色，并没有构造出 25 点图。
