# 《点集拓扑》Fell 超空间与一点紧化的 Vietoris 同胚

固定教材对象：第 182 章定理 182.1（第 29–41 行），
固定 Git 修订 `9619e946769a296c10806867a75ce91b94ef6b4c`。
[精确来源索引](SOURCE_INDEX.jsonl)。
整文件 SHA-256 `75445a085b9051d5673312b55646d2db8e481b74e2f1596162b02bcea71e0721`，
原文定理片段 SHA-256 `e7d7547a7f082ffe3bc74991f555c6be0f2993534a5657696c52dd63fdedc421`；
含前置定义、子基和定理证明的第 7–41 行 SHA-256 `f6715a76d01ee592b77f1bf57be9f4eae703ed9776130cc6e34ccce4be92da54`。
独立第二轮严格数学审核成果 `math1227-audit-point-set-topology-second-pass-181-192-done`
（结果树 `314cbb61b2d7756a73bc06d8ae7ada57fd819e48`）与当前稿源的整文件和上述片段均逐字一致。

[Lean 模块](../FellOnePoint.lean) 对应
[稳定锚 h-ee732108a54efd0f](../../../source-anchors/topology-fell-one-point/01-fell-one-point.md)。

## 数学内容

查验 pinned Mathlib 及本库，现有 Mathlib 有真实的一点补充紧空间 `OnePoint X`、
实际 `NonemptyCompacts (OnePoint X)` 的 Vietoris 拓扑和对应子基性质，
但没有现成 Fell 拓扑和教材本定理，故直接复用前者而非复制。
为不覆盖 Mathlib 对既有闭集类型的拓扑，本模块定义独立的 `Fell X` 类型，
每个对象恰为一个闭子集，包含空集；`fellSubbase` 精确由命中开集、避开紧集组成，
其拓扑实例直接使用 `generateFrom` 生成，而不是通过目标诱导拓扑定义。
`InfinityCompacts X` 直接是已经带有 Vietoris 拓扑的实际 Mathlib 非空紧子集类型的
子类型（包含 `OnePoint.infty`），保留真实子空间拓扑。

公开定理 `exists_fell_onePoint_homeomorph` 给出实际同胚，并精确陈述同胚对每个闭集的
值在实际一点紧化中等于标准嵌入的集合像与额外单点的并。
私有 `fellEquiv` 显式构造此映射及逆向取集合逆像的映射。
源闭集加入无穷远得到一点紧化闭非空集，因紧化本身紧而紧；
目标紧集在局部紧 Hausdorff 的一点紧化中闭。证明彼此互逆。
`continuous_fellEquiv` 逐一分析两类 Vietoris 子基在额外点属于/不属于开集时的四种情形，
得到与原 Fell 子基中的命中、避开以及全空间、空集一致的集合等式。
`continuous_fellEquiv_symm` 对 Fell 两类子基证明逆向映射的逆像等于
命中原开集在一点紧化中的开像、包含于原紧集在一点紧化中闭像的补集；
复用实际 Vietoris 子基开集定理得到逆向连续性。
这是真实比较独立拓扑生成器，两侧非通过预设同胚定义。
额外外部导入例验证空集确映到无穷远单点，以及原空间本身紧 Hausdorff 时同一定理适用。
只计原文定理 182.1 一个对象、一条公开锚定 Lean 定理。
另有模型及支撑声明（4 个公开类型/定义/实例，自动生成的 ext，
私有 6 个证明定理、3 个定义），不计其他教材定理。
未声称完成182.2或182.3。

## 验收

固定 Lean 4.29.1（`f72c35b3f637c8c6571d353742168ab66cc22c00`）、
Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。
真实隔离 `lake build MathLibrary.Topology.FellOnePoint` 通过（924 jobs）。
真实外部导入例通过；分别打印公开定理、全部私有定理及定义、公开类型与实例和 ext
的公理，15 项报告均仅含标准 `propext`、`Classical.choice`、`Quot.sound` 的子集，
没有其他公理或占位证明。
共享 `verify_sources.py` 校验固定一个原文对象的整文件/片段双哈希及一条公开定理的
真实声明和传递公理。Math Workspace 隔离 prepare、lean verify/capture/build/coverage/dependencies
通过；只有本次新锚一项，没有改动原文、前批成果或共享导出入口。
