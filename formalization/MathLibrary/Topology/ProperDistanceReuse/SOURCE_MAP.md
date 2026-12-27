# 《点集拓扑》真度量距离函数及逃离紧集：Mathlib 直接复用

固定教材对象：第177章命题177.3（第47–52行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git、严格第二轮独立审核成果 `math1227-audit-point-set-topology-second-pass-169-180-done`
（结果树 `22c75cf3b9c1ae68db1e05a91d47cb7f0184a2fa`）及当前稿源逐字一致。
整文件 SHA-256 `2be5e79267db3bd290451b651be57d9b80317d49a227b1b851a013451fe950fd`；
命题第47–52行 SHA-256 `89455dc79ad86e6bf7c8566ba7b1af64c3ab0024fdff98083e60fba85cf58d87`；
含后续中心无关叙述第47–54行 SHA-256 `c636f828f53ede2c6fa665024076754514afe4eb2daaad013d0265eb7f8dde59`。

[匿名 Lean 语义复核模块](../ProperDistanceReuse.lean) 对应
[稳定锚 h-e97ebeabbc246c21](../../../source-anchors/book-point-set-topology/17703-proper-distance-reuse.md)。
独立书域页 `book-point-set-topology/17703` 填补17702、17704之间正式分页号。

## 直接复用，不重复创建定理

本对象完整对应固定 Mathlib 已有标准声明。
索引使用 `status: mathlib`，不使用 `proved`，不新增任何具名重复声明。
[语义验收模块](../ProperDistanceReuse.lean) 仅有四个匿名 example，
实际编译核验教材原句而不向外公开同义包装定理。

- 非负实距离：`dist_nonneg`。
- 真实距离函数为真映射：`isProperMap_dist`。
  实际连续性由 `IsProperMap.continuous`。
  任真实实数子水平集等于对应闭球，由 `Metric.mem_closedBall'`；
  真度量下紧性由 `ProperSpace.isCompact_closedBall`。
- 实际序列逃离每一紧集的条件：`Filter.hasBasis_cocompact`、
  `Filter.HasBasis.tendsto_right_iff`、`Filter.eventually_atTop`、
  `Set.mem_compl_iff` 将余紧滤子收敛精确展开为每个紧K存在n₀且
  对每n≥n₀有 a n 不属于 K，原文的实际数学量词，不是随意另定义的“逃离”。
- `comap_dist_left_atTop_eq_cocompact` 真度量情况下固定中心距离拉回
  atTop 等于余紧滤子，`Filter.tendsto_comap_iff` 将上述收敛精确变成
  Tendsto (dist o ∘ a) atTop atTop。不同中心亦同余紧滤子，故判据无关中心。

4个匿名例实际编译通过：原文非负连续距离函数及全部实子水平紧，
标准IsProperMap、任意紧集上的最终离开与真实距离趋无穷的精确iff、中心改变的iff。
11个实际复用的标准 Mathlib 声明及其精确 import 模块、公理结果见索引。
本次 1 个 Mathlib 复用编号对象、0 个命名新增声明；不作为本库新证明数加计。
未复刻 Mathlib 标准定理。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.ProperDistanceReuse` 通过（1238 jobs）。
对11已存在 Mathlib 声明实际打印公理，7标准三公理、3仅 propext/Quot.sound、1无公理；
来源校验脚本重放这些真实声明的公理及源哈希/锚。独立逐字核对固定原文和独审稿。
不向 Math Workspace Lean 扫描添加伪本地命名定理：其正式页实际结构可核验，
源索引直接绑定真实 Mathlib 标准声明，匿名 semantic 模块通过真实内核构建。
独立 Math Workspace prepare/lean verify/capture/build/coverage/dependencies 均正常结束，
正式页 bookKey=book-point-set-topology、chapter=17703、issueCount=0，prepare零错误/警告。
本地具名声明为0，故扫描0匹配/0声明；coverage如实列该命题为本地无Lean锚具名声明，
不能混作局部BuildPassed锚。源索引计算为真实Mathlib复用，由实际11声明公理回放和
匿名例真实构建验收，不添加包装定理掩盖扫描统计。
临时合并17702/17703/17704/17801书域投影验证17703回填后章内gap消失，
仅17801跨章编号分组间距仍一警告、零错误。未修改教材、前批、共享入口或配置。
