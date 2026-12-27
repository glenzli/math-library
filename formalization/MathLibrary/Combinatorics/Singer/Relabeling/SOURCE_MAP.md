# Singer 指数迹集的两种重标记

本批对应固定 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中的习题 2.4 及配对题解。两个文件的原字节与教材独立验收结果树和本地 `origin/main` 一致。[教材第二章](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/02_singer_difference_sets_from_trace.md) · [配对题解](../../../../../books/msc-05-cyclic-difference-sets-and-symmetric-designs/SOLUTIONS.md#第二章) · [来源索引](SOURCE_INDEX.jsonl)

`multiplied_trace_support` 用乘子 `a` 乘每个指数对应的实际商类后，检查所得商类是否属于迹零集合。`mem_multiplied_singer_support_intCast` 把该定义在整数代表上核对为 `T(aγⁱ) = 0`。`trace_mul_eq_smul_of_class_eq` 给出题解所用的底域单位缩放，取 `b = γᵗ` 和 `x = γⁱ` 即得相应的迹等式。若 `a` 的商类坐标为 `t`，乘积坐标就是 `i+t`，因此 `multiplied_trace_support_eq_translate` 证明所得集合为 `D-t`。

`power_coordinates` 先把新编号 `i` 乘以模 `v` 的单位 `u`，再用原坐标映射。`power_coordinates_generator` 证明新单位坐标的商类生成整个商群。`mem_power_indexed_trace_support_intCast` 允许任选这一商类的单位代表 `δ` 来检查 `T(δⁱ)=0`。对与 `v` 互素的指数，`mem_coprime_power_singer_support_intCast` 验证可取 `δ=γᵘ`。因此新集合为 `{i : ui ∈ D}`，`power_indexed_trace_support_eq_inverse_image` 核对它恰是 `D` 经 `u⁻¹` 乘法所得的像。

`singer_index_actions` 汇总两条集合等式。它以[原 Singer 构造](../Construction/SingerDifferenceSet.lean)为起点，并复用[保持差集参数的仿射变换定理](../../DifferenceSets/Operations/ComplementRelabel.lean)，在同一阶为 `q²+q+1` 的编号群中得到区组大小 `q+1` 及差的重数 `1`。

原样教材快照的 Math Workspace `prepare`、`lean verify`、`lean coverage` 得到零个原生稳定锚点。索引用固定修订、原行区间、两级 SHA-256 和原题标识定位。复核使用 Lean 4.29.1 和 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。从 Lake 根使用已编译模块运行下面的源码和公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/Singer/Relabeling/SOURCE_INDEX.jsonl
```
