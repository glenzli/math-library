# 《点集拓扑》双不变度量群的陪集商度量

固定教材对象：第194章定理194.1（第18–45行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核193–196章
结果树 `084d74a79e7e64dd80d77ee0eb3a00630ffeca20` 与当前稿整文件逐字一致。
整文件 SHA-256 `c3e8c823667e0acc48c2f17250962aeb28d0b46412de717e33aa9c8eead3ee8f`，
定义与定理第7–45行 SHA-256 `c2f90172fadbad43cf9d563d8f8b6aac70a07dc662ca5532aedf777b8a2cf6dc`，
完整定理18–45行 SHA-256 `396df3f2c3944269c2fc7029fda9bc13205d6ec19bc625fffca9e674e1739467`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-07ded43202aa51d4](../../../source-anchors/book-point-set-topology/19401-biinvariant-coset-metric.md)。

## 完整数学语义

[Lean模块](../BiinvariantCosetMetric.lean) 采用Mathlib实际 `G ⧸ H` 陪集空间与原商拓扑，
对非正规闭子群同样成立，不假设存在商群乘法。

* `fiberDistances` 取两个实际商纤维之间所有点对距离，`cosetDist` 取实际实数
  下确界。右不变性、实际陪集代表所差的子群元素证明 `cosetDist_mk_lt_iff` 严格
  逼近判据、`cosetDist_mk_eq_sInf` 原固定代表公式及代表无关性，完全没有假设
  下确界一定取得。
* 私有有界、非空、零自距、对称、三角不等式等证明真实度量公理。三角不等式
  取各自近似代表后，以右不变性对齐子群乘子，实际逼近误差趋零；闭子群使真实
  商纤维闭，`infDist` 对闭非空纤维的零值判据严格分离不同陪集。
* `quotientMetric` 通过标准 `MetricSpace.ofDistTopology` 构造实际 MetricSpace，
  所用拓扑就是原商拓扑，`quotientMetric_topology_eq` 给实际结构相等，
  `quotientMetric_dist_eq` 精确给实际距离的原下确界公式。
  `ball_eq_image` 给任实半径的商开球与原群开球商像精确等式。
* `left_action_isometry` 在一般闭子群场景证明真正的左群作用等距；
  正规子群时 `left_mul_isometry`、`right_mul_isometry` 给实际商群两侧乘法等距。
  后者真正使用正规子群共轭封闭性。

构造的度量只要求右不变性，左作用等距另用左不变性，源双不变假设均已真实使用。
原群拓扑由输入MetricSpace给定，既有 IsTopologicalGroup 对该拓扑成立。
这里只证明普通度量、闭子群分离、商拓扑与双不变性，不宣称完备或 proper；
这两个是后续独立编号对象。

完整1个源对象，7锚声明及7公开支持（总14公开，其中3定义），另8私有辅助。
6外部实义例验证真正距离公式、开球像、商拓扑、左作用、正规商群左右乘法，以及
投影实际距离不大于原距离。Mathlib既有标准商、infDist、原拓扑度量构造均直接复用。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。实际隔离1649 jobs构建成功；
第1源对象及14公开声明由 verify_sources.py 真正核源和公理重放，8私有同源独立公理重放，
均仅标准三公理。6外部验收例实际编译。Math Workspace prepare/lean verify/capture/build/
coverage/dependencies 通过，1 matched/current/build-passed、7锚声明、0 unknown。
正式独立书域 book-point-set-topology、chapter=19401、issueCount=0、
独立 prepare 零错误警告；跨章编号间距在全书可能仍产生 gap 警告。
依赖比较1 unavailable（无另注Markdown依赖），不是构建失败。
仅保留本地验证成果，不修改教材、旧批、共享路径或受限范围，未提交推送。
