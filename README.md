# 正规语言交错的状态复杂度

这里收录固定行数的可达性证明、方阵的概率计数，以及具体矩阵的末字母分析。70 阶候选已经逐格给出；它是否不可达仍待证明。

| 主题 | 材料 |
|---|---|
| 六行、7×7、7×8 | [六行重建证明](archive/packages/shuffle_six_rebuilt/) · [六行独立审查](archive/packages/shuffle_six_audit/) · [7×7](archive/packages/shuffle_7x7_proof/) · [7×8](archive/packages/shuffle_7x8_proof/) |
| 宽度归约、渐近界与概率存在性 | [历次研究稿与程序](archive/manuscripts/) · [70 阶概率计数](archive/packages/shuffle-threshold-70/) |
| 显式候选与订正 | [70 阶位表和刚性证明](archive/packages/shuffle70-explicit-candidate/) · [506 阶候选的可达性证明](archive/packages/shuffle506-reachability/) |
| 70 阶末字母 | [纤维分拆](archive/packages/shuffle70-fiber-gluing/) · [安全覆盖](archive/packages/shuffle70-safe-cuts/) · [循环覆盖](archive/packages/shuffle70-cycle-cover/) · [路径一致性](archive/packages/shuffle70-path-consistency/) |

[归档说明与核验范围](archive/README.md)。下面是本次公开的逐行允许集定理。

## 一个无须预定行箭头的末字母障碍

Brzozowski 等给出了正规语言交错运算的状态复杂度上界，并把一般紧性问题归约为可达性。Caron、Luque 和 Patrou 给出了组合重述。本记录研究同一模型下的具体 70 阶位表。此表从初始单格不可达，仍是待证命题。[原始论文](https://arxiv.org/abs/1512.01187) · [组合重述](https://arxiv.org/abs/1905.08120)

## 定理

在 box.json 中，第一个数是列 45，第二项是按零基行标签排列的 70 个自然数掩码。第 a 个掩码的第 d 位为一时，允许 f(a)=d，记允许集为 D_a。各行独立选择。对于满足这些约束的任何行函数 f 和任意列函数 g，没有前驱 P 可以精确生成该位表。每个 D_a 都有至少两种选择。行函数的确切数量为

    12626821916911516971165844323502820470722517371003695497806421772206080000

证明。记 R_i 为第 i 行的邻域，并令

    I_i = ⋃ { R_a : i∈D_a }，    O_i = ⋃ { R_d : d∈D_i }。

若目标一格 (i,j) 被行分支命中，则有源格 (a,j)，其中 f(a)=i。它的另一个像 (a,g(j)) 必在目标中，故 g(j)∈I_i。若由列分支命中，则存在源格 (i,b)，g(b)=j，其另一个像 (f(i),b) 给出 b∈O_i。以上两条对不同源格同时命中同一目标也成立。

位表和域掩码满足两条包含关系的否定：

1. 对任意 j,k，都有行 i 满足 j∈R_i 而 k∉I_i。
2. 对任意 b,k，都有行 i 满足 45∈R_i、k∉I_i 且 b∉O_i。

取 k=g(j)。第一条迫使列 j 的某个一格由列分支命中，所以 j 有原像，g 是有限集上的置换。令 b=g⁻¹(45)、k=g(45)。第二条给出的格 (i,45) 既不能由行分支命中，也不能由列分支命中，矛盾。该论证对任意指定的行域表都适用，只须其满足上述两条。没有使用 f 单射、指定终点的唯一原像或任何循环分解。

## 与上一项结果的关系

上轮固定一条有 24 条箭头的开路径，并要求其终点没有额外原像。本定理取消了这些假设，改用逐行目的集合；两种假设限定不同的函数族。box.json 第三项给出一个真实的 70 圈，按所列顺序循环即得，它含箭头 36→12，而上轮路径要求 36→48。每个输入取域中最小目的标签则得到秩 25 的非置换。旧结果所说的匹配通过针对的是列弧图；它没有蕴含真实末字母存在。

每个输入至少可选两个目的标签是对任意行函数的陈述。如果另行要求 f 为置换，选择不再独立。也不能把同一域表任意重编号而保持原矩阵不变。要证明不可达，仍须排除所有非恒等末字母，或另证每个可能前驱均不可达。

## 复核

运行 python replay.py，脚本使用标准库检查原始位表 SHA-256，以域定义重算两个邻域并集、具体分离条件、圈延拓及函数数量，同时比较 Lean 内嵌数据和输入文件。Lean 4.33.1 配相应 Mathlib 下运行 lean DomainBox.lean。DomainBox.impossible 从两分支定义证明具体域表的全称排除，并在内核中判定两个有限分离条件。公理报告为 propext、Classical.choice、Quot.sound。域表的选取不参与论证；不需要遍历域内的行函数或任何列函数。
