# 《点集拓扑》Hewitt 实紧化与唯一连续延拓

固定教材对象：第190章定理190.1（第24–30行），固定 Git 修订
`9619e946769a296c10806867a75ce91b94ef6b4c`；[精确来源索引](SOURCE_INDEX.jsonl)。
固定 Git 整文件 SHA-256 `b680d0bdbf1ac87f24add9d2276bbfbbbd12a5c0d478e7f51169eeed416bf3e0`。
独立严格第二轮数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）及当前稿源整文件 SHA-256
`785bd0f61c583b001528ee2790f237b6480488f50c724fd932c31bedbe17e8a0`；差异仅第7行后续闭子空间性质更正为非空闭子空间。
本定理实际需要的实紧定义（第7行前两句）逐字一致，SHA-256 `4d2f18b3c20ae9c0692a1acbfd8d58a5a468eb0785d43de6c1c56d7fba968e02`；
前置实际求值闭包及本定理完整证明第9–30行逐字一致，SHA-256 `bf0018f185d0b1419a226d5f338b017a91ab79569d4c0e759e294eaa207def28`；
本定理准确原文片段 SHA-256 `4f63d5f42b09732c0de1a26de5b0d230a9339b3e88bc20e4fcc09e58a90a5994`；
后续唯一性与原空间若实紧则没有新增点的说明第32–34行 SHA-256 `14e954329a6312e96b30b64b1559b5c45745151a298d9bb9945044e2d280dbf3` 也一致。
分别记录整文件版本差异与本数学对象精确的独立审核证据，不冒称全部整文件相同。

[Lean 模块](../HewittRealcompactification.lean) 对应
[稳定锚 h-c4e600a61a9906fb](../../../source-anchors/topology-hewitt-realcompactification/01-hewitt-realcompactification.md)。

## 数学内容

查验 pinned Mathlib 及本库，已有完整的实值连续映射类型 C(X,ℝ)、实际乘积拓扑、
完全正则分离、闭包、闭嵌入的范围同胚及稠密等化等结果，直接复用这些；
无现成 Hewitt 实紧化和对实紧目标的该泛延拓定理。
`evaluation` 取原空间全部实值连续函数为真实坐标（不限制有界），用实际乘积求值。
`Hewitt X` 恰为真实求值像闭包的子类型，`hewittUnit` 为标准求值到该闭包。
公开支撑声明证明求值及标准映射连续；密性由范围因子满射与闭包内稠密包含得到。
公开锚定 `hewitt_closedEmbedding` 说明实际 Hewitt 空间是实数积的闭子空间；
在原非空空间情形它自然非空。没有预设该空间紧，也未使用紧化的假泛性质。

真实 `hewittUnit_isDenseEmbedding` 使用 T35Space（完全正则 + T0，
在该条件下为 Hausdorff）给出的连续实函数分离点，证明标准映射单射。
对于任一点原邻域，取其中包含该点的开集；完全正则性取得真实连续单位区间函数
在点处为0，开集外为1，将其作为实值连续坐标，
取坐标小于1/2的柱集在求值闭包中的相对开邻域，逆像落入原邻域。
由实际稠密嵌入判据得到原拓扑嵌入，而不仅是点分离。

主公开定理 `hewitt_extension_unique` 采用任意索引类型 I 及实紧目标的真实
闭嵌入 i:Y→(I→ℝ) 作为定义中的见证，不限制 I 可数或 Y 可度量。
给定连续 p，每个目标实坐标 i(a) 与 p 的复合是实际 C(X,ℝ) 中一项；
组装这些坐标在 Hewitt 的投影得到实际积空间值连续映射 G，
精确满足在每个原求值点 G=i∘p。闭集 range i 的逆像包含稠密原空间的像，
因此含整实际 Hewitt。取闭嵌入到其范围的真实同胚之逆，得到 Y 值连续延拓。
目标 Hausdorff 从其真实嵌入实数积获得，由稠密像的等化定理得到实际唯一存在式。
没有要求映射有界、目标紧或目标预先给定延拓泛性质。
额外外部导入例验证原非空 T35 假设下任意实数积闭子空间，
直接实数可数积（无统一有界条件），以及若原空间已实紧则标准映射满射
（通过本定理对恒等映射延拓并用稠密唯一性）。
本次只计定理190.1一个编号对象、三个公开锚定定理（实际闭子空间、实际稠密嵌入、唯一延拓）。
额外3公开类型/定义、2公开连续支撑定理和2私有定理，共10项新声明。
不声称后续定理190.2、命题190.3或推论190.4已完成。

## 核验

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.HewittRealcompactification` 通过（1735 jobs），
外部三个导入例真实编译通过。全部10项新声明公理仅依赖
`propext`、`Classical.choice`、`Quot.sound`，无新增公理及占位证明。
共享 `verify_sources.py` 检验一个固定原文对象的整文件和定理片段双哈希、
实际锚及三条公开声明的真实类型与传递公理；额外逐字对比独审相关片段。
Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies
通过，本次1锚3公开锚定声明、零未知零漂移、真实内核构建通过。
未改原教材、旧模块或共享入口。
