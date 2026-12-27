# 二元正交阵列与四元域斜率例

本批对应教材 Git 修订 `60824fdc9169614e9c27d38686b90b4f7387a47f` 中的习题 2.2、2.3 和配对题解。正文、题解均与已独审的教材结果树及本地 `origin/main` 字节一致。[教材第二章](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/02_orthogonality_and_orthogonal_arrays.md) · [配对题解](../../../../../books/msc-05-latin-squares-and-orthogonal-arrays/SOLUTIONS.md#第二章) · [来源索引](SOURCE_INDEX.jsonl)

习题 2.2 的四行由四个不同地址生成，符号列取模 2 和。`binary_array_data` 核对四条原行、奇偶条件和阵列尺寸。`binary_array_is_orthogonal` 复用阵列与拉丁方的对应，证明任意异列给出有序符号对的双射。`binary_array_address_square` 通过实际地址列读出矩阵 `[[0,1],[1,0]]`。二元阵列的列数上界为 3，因此不能添入第四列。

习题 2.3 使用实际商环 `AdjoinRoot gf4_polynomial`。在二元域逐个检查两个可能的根，由标准二次不可约判据和 AdjoinRoot 的域实例得到四元域。标准幂基确定基数为 4。`gf4_elements` 检查 `0, 1, α, α+1` 穷尽所有元素。`gf4_alpha_sq`、`gf4_alpha_mul_alpha_add_one` 与 `gf4_nonzero_elements_and_inverses` 核对根关系和三个非零元素的逆。

`gf4_slope_family_maximum` 把[已证的有限域斜率构造](../AffineConstructions/SlopeSquares.lean)应用于这一商域。全部非零斜率正好是 `1, α, α+1`，构造给出三个不同的两两正交拉丁方，并达到上界。`gf4_ordered_pair_cell` 用不同斜率的配对双射核对指定取值 `(1, α)` 恰来自格 `(α+1, 0)`。

原样教材快照的 Math Workspace `prepare`、`lean verify` 和 `lean coverage` 检测到零个原生稳定锚点。索引使用固定修订、原行区间、两级 SHA-256 和原题及题解标识定位。复核使用 Lean 4.29.1 与 Mathlib `5e932f97dd25535344f80f9dd8da3aab83df0fe6`。从 Lake 根使用已编译模块运行下面的源码和公理重放。[项目复核流程](../../../../README.md)

```sh
python3 verify_sources.py --index MathLibrary/Combinatorics/LatinSquares/BinaryArrays/SOURCE_INDEX.jsonl
```
