# 《点集拓扑》轨道与稳定子陪集空间同胚

固定教材对象：第171章定理171.4（第65–76行）。固定 Git
`9619e946769a296c10806867a75ce91b94ef6b4c`、严格第二轮独立审核成果
`math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）和当前稿整文件逐字一致。
整文件 SHA-256 `14bb64c5d3ab31e7b350b3f8d014a523e27bc8221603b6a9eab43fd0c3e1a9cb`，
原作用定义至第76行 SHA-256 `d83b51c6b5cd1bb34d550d5b69fd6f3211f2ae33fe9c0a3fe052878e9bae4dcd`，
完整定理65–76行 SHA-256 `67afee451302d27c622f9e041d50a4012923f5a2c101bd2b76b3b81b8c2be26a`。
[精确来源索引](SOURCE_INDEX.jsonl)；[稳定锚 h-240468b05d619393](../../../source-anchors/book-point-set-topology/17104-orbit-stabilizer-homeo.md)。

## 数学语义

[Lean模块](../OrbitStabilizerHomeo.lean) 使用 Mathlib 的实际左陪集商
`G ⧸ MulAction.stabilizer G x` 与真实轨道子空间 `MulAction.orbit G x`。
不假定稳定子正规，不把陪集空间错误当作商群，也不把普通集合等价冒充同胚。

* `stabilizer_closed`：稳定子等于连续轨道映射的单点原像，故闭。原空间 Hausdorff、
  连续作用保证结论，甚至不需群紧。
* `orbit_stabilizer_homeomorph`：Mathlib既有代数等价
  `MulAction.orbitEquivQuotientStabilizer` 直接复用；借实际
  `QuotientGroup.isQuotientMap_mk` 连续复合判据和轨道映射连续得连续等价。
  陪集商由紧群的实际商构造紧致，轨道子空间 Hausdorff；直接用
  `Continuous.isClosedMap` 与 `Equiv.toHomeomorphOfContinuousClosed`
  构成真实同胚，正逆连续。
* `orbit_stabilizer_homeomorph_apply`：对每一群元素，陪集经此同胚的实际值就是
  该群元素作用于给定点的像。

三个项目声明共同绑定1完整编号对象（其中1为真正Homeomorph定义），不把Mathlib
已经存在的代数等价或通用同胚构造当作新增。无需群自身Hausdorff和拓扑群乘法连续，
只需紧群、连续作用、原空间 Hausdorff。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。实际隔离1272 jobs构建通过，
4外部验收例证明闭稳定子、实际同胚存在、代表元公式及逆连续。
verify_sources.py 固定源、稳定锚、3项目声明公理实际重放，均仅标准三公理。
Math Workspace prepare/lean verify/capture/build/coverage/dependencies 真核验通过：
1匹配/current/build-passed，3绑定声明，0 unknown；正式书域 book-point-set-topology，
chapter=17104、issueCount=0。17102–17104联合扫描零错误警告。原章171.1仍单独未计，
不能宣称全章全部编号完成。依赖比较1 unavailable（独立源页未另外标注依赖）。
只保留本地验证成果，不修改教材、共享入口、旧批或受限范围。
