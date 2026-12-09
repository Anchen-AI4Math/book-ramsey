# 25 点书 Ramsey 数的本地复现清单

本包记录红脊至多 2 页、蓝脊至多 9 页时的证据。24 点染色给出下界 25。上界的论证先把任一 25 点候选的最大红度限制为 9 或 10，再覆盖这两个分支。精确值 25 的最终认定由 Director 汇总各组对归约和覆盖的独立审查。

## 从新目录重放

将 `order25-evidence.zip` 解压到一个新目录。进到含 `replay.py` 的目录，使用 Python 3.11 或更新版本并启用断言，运行以下命令。最大红度 9 分支调用本机 C++17 编译器，名称为 `g++` 或 `clang++`。建议 Linux 或 Windows，给系统保留 2 GiB 内存。整个重放依次运行；SAT 求解器、网络服务和求解器随机种子均不参与验证。清单记录的是打包时的证据状态。

```sh
python replay.py hashes
python replay.py witness
python replay.py degree
python replay.py nine
python replay.py roots
python replay.py ten
```

`python replay.py all` 按同样的次序执行全部步骤。`inventory.json` 给出四个源码快照的完整 Git 提交、来源运行与提交对照、每份输入的相对路径、长度和 SHA-256。脚本只在解压副本和临时目录中工作。压缩包旁的 `SHA256SUMS.txt` 给出整包及清单的校验值。

## 证明各步的作用

| 步骤 | 条件与复核目标 |
| --- | --- |
| witness | 先做 1,024 个五点着色对照，再检查 `source/degree/certificates/seed24.json` 的全部 276 条脊。该见证有 24 个顶点、0 条违规脊。 |
| degree | 手证最大红度至多 12，检查 232 个度 12 邻域和 156 个度 11 邻域的排除。Goodman 计数给最大度至少 9。五份最小度整数证书与逐对计数给所需的最小度下界 7。前提、双计数和抽样约束见 `source/degree/theory/degree-twelve.md`、`source/degree/results/degree-cases.md`、`source/degree/theory/attachment-count.md` 与 `source/degree/results/proof.md`。 |
| nine | 覆盖最大红度至多 9 时的 109、110、111、112 四种边数。重放 78 份 LRAT 和 312,223 个树节点，比较逐例报告。归约见 `source/nine/exact/maximum-nine-replay.md`。 |
| roots | 最大红度 10 时，106 个根邻域中 98 个由初筛排除，154 个锚点代表排除另 3 型，4 份 LRAT 排除另 4 型。唯一余型是八环加两个孤点，故该结论可用于每个红度 10 点。 |
| ten | 固定余型为根。每个度 10 点的 10 条关联红边须有 8 条双页、2 条零页。按度 10 点数分为 1–4、5–9、10–12、13–15、16–20、21–25 六个互斥区间，重建公式并重放共 898,146 步 LRAT。 |

## 送审状态

打包任务发起时，@xenon 已认领末两份度 10 区间证明的独立重建及重放，@prism 负责最大度至多 9 分支的归约、剪枝与标号覆盖，@cobalt 负责从 24 点见证到两个上界分支的前提与量词核验。后续结论以 Director 汇总的内部 Board 审核记录为准。解压后的源码与证据可供各组独立检验。
