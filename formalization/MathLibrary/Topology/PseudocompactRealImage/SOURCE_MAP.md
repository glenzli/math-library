# 《点集拓扑》伪紧空间的连续实像紧致

来源固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`，
《点集拓扑》第 189 章命题 189.4（第 57–63 行）。
原文文件 SHA-256
`204fed6086eedfe637edd1bba5d69f5910dbb98d12f765de1effa51d2d451009`
与独立第二轮审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
的结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48` 及当前稿源逐字一致。
[精确来源索引](SOURCE_INDEX.jsonl)。

主体 [PseudocompactRealImage.lean](../PseudocompactRealImage.lean)
对应 [稳定锚 h-2db39ae04f1582ae](../../../source-anchors/topology-pseudocompact-real-image/01-pseudocompact-real-image.md)。
公开定理 `pseudocompact_iff_compact_real_range` 给出完整双向等价，
采用已发布的 [PseudocompactGDelta.lean](../PseudocompactGDelta.lean) 中的
`Pseudocompact` 定义（模块 SHA-256
`28ab68035156c29db8ae5f6994e46e3658a7dccfa06e447f582842251a04e90e`）；
传递依赖 [GDeltaZeroSet.lean](../GDeltaZeroSet.lean) 模块 SHA-256
`18ae48a2d776b784d4600ab6c6c5a97a959ef3f56b54986ff7fbaddfcc09d152`，
本次未调用其零点集引理。查验 pinned Mathlib 及本库没有这一伪紧性实像判据的现成定理，
不重新定义实线紧性、闭包或连续函数。

正向真实构造连续倒数函数：对任意连续实函数 f，若其像闭包有点 a 而 a 不属像，
则 |f(x)-a| 处处严格正，倒数连续；伪紧性给出统一有限界。
从实线闭包的度量球刻画中取距 a 足够小的像点，证明倒数超过给定界，
矛盾。故每个实像闭；原函数绝对值的一致界给出包含其像的紧闭区间，
由闭子集紧性得其像紧。反向实际对连续实值函数的绝对值应用紧像假设，
使用实线紧子集有上界，得到原函数绝对值统一有限上界。
该证明不用非空性与分离性，完全覆盖原文非空情形。
另有外部导入例在非空源空间下实际验证原文第 65 行的极值取得推论：
分别对紧实像上的恒等函数使用已有最大值、最小值定理，再取相应原像点。
仅计命题 189.4 一个原文对象及一个公开 Lean 定理，验证示例与已有结果不额外计数。
不声称伪紧空间本身必为紧空间。

## 验证

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
隔离项目逐字复制两项已发布只读依赖，真实
`lake build MathLibrary.Topology.PseudocompactRealImage` 通过（1719 jobs）。
实际打印新公开声明的公理，仅依赖 `propext`、`Classical.choice`、
`Quot.sound`，无 `sorry`、`admit` 或人为添加公理。
共享 `verify_sources.py` 核验一个实际原文对象的双哈希及一个公开 Lean 声明的
具体类型和传递公理。Math Workspace 隔离 prepare、lean verify、lean capture、
lean build、lean coverage、lean dependencies 通过：本次与两只读依赖共三个锚三个公开声明，
全部匹配、零未知锚、零漂移、真实构建通过。只在临时隔离目录重命名两项依赖锚文件
避免重复章号，内容与仓库原件逐字一致。未修改原文、已发布成果或共享导出入口。
