# 《抽象代数》第 34 章 Burnside 标记

来源固定于 `5d7c62adc0ad973366769a3ffee6ac7126f478d8`。所选正文及配答片段与 `6f4b415d6c45dd7d20e41ce8e4eee7ab393280f4` 和验收时工作区的字节一致。配答总文件在工作区还有其他修订，原文校验以索引中的所选跨度为准。

| 原书对象 | 状态 | Lean 内容 |
| --- | --- | --- |
| 定理 34.1 | `proved` | 任意有限群的正规化子平均同余充要判据。按子群阶数递降剥离轨道，证明对角整除、系数恢复与唯一性。 |
| 练习 34.1 及配答 | `proved` | 按实际循环商群的元素阶求和，给出全部 $C_6$ 正规化子同余。样例模 6 失败，模 3 和模 2 成立。 |
| 练习 34.2 及配答 | `proved` | 从陪集固定点数导出相邻差整除、唯一轨道系数、实际作用的非负判据及同余等价。 |
| 练习 34.3 及配答 | `proved` | 八阶二面体群的实际左陪集作用给出八个标记。验证中央半转、反射正规化子指数及七条同余的逐项代入。 |
| 练习 34.4 及配答 | `proved` | 将一般正规商群的求和按实际射影直线分组，对应全部中间子群，得到每线 $p-1$ 项和模数 $p^2$。证明任何单个陪集生成的子群原像均为真子群。 |
| 练习 34.5 及配答 | `proved` | 判定两组 $C_4$ 标记，构造第二组的实际七点作用。 |

练习 34.2 和 34.5 在 [CyclicMarks.lean](CyclicMarks.lean)，练习 34.1 和 34.3 在 [NormalizerMarkExamples.lean](NormalizerMarkExamples.lean)，练习 34.4 在 [ElementaryAbelianMarks.lean](ElementaryAbelianMarks.lean)。定理 34.1 的正规化子商计数在 [NormalizerCosetMarks.lean](NormalizerCosetMarks.lean)，递降构造及完整双向判据在 [BurnsideMarkCriterion.lean](BurnsideMarkCriterion.lean)。定理中的虚有限作用采用第 33 章的整数轨道坐标，矩阵列由实际左陪集作用的固定点数给出。完整的原文、配答、锚点和依赖公理记录见 [来源索引](../../source-anchors/book-abstract-algebra/burnside-marks-source-index.jsonl)。

Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6` 下，定理的两个新模块分别通过隔离单目标严格编译。通过八阶二面体群的实际标记、带负系数的轨道组合及失败同余的独立验算。本轮回放 59 条声明，包含 9 条 Mathlib 支撑声明，传递公理为 `propext`、`Classical.choice`、`Quot.sound`。五道旧题的来源、配答和既有文件哈希已复验，旧模块沿用原隔离构建证据。局部索引现覆盖 6 个完整对象，其中 1 个是本轮升级的原 partial。

将本章五个模块编译到固定工具链的导入路径后，可执行来源索引校验。

```sh
cd formalization
python3 verify_sources.py --index source-anchors/book-abstract-algebra/burnside-marks-source-index.jsonl
```
