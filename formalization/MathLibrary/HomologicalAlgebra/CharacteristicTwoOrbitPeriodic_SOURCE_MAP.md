# Primitive binary orbit: characteristic-two periodic small model

- Exact source: [books/homological-algebra/27_cyclic_norm_and_word_periodicity.md:58–62](../../../books/homological-algebra/27_cyclic_norm_and_word_periodicity.md#L58-L62), SHA256 `bb8825c5d27ef5c08a4626d805473b8a92604ff9e5604890bb87cabe18ef99dc`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:946–950](../../../books/homological-algebra/SOLUTIONS.md#L946-L950), SHA256 `03c578258b3405a54851021b96c4d19ddd890cc20e2bf80b4db88f07ea91e6fc`.
- Fixed Git revision: `3194fbf7fcfe6f2fcf83d55031974e26a49d4a74`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 5–32: `e01f3c0f6a0a4fc076737d6cb4ebb6fc02a11251851ed6dd35550504771964e1`, 34–48: `2263eeeccf66dd229d32b0f32e0105f2703d66dd6adad9667bcd37535e41a370`.
- Published direct/transitive dependencies exact SHA: CyclicOrbitHomology `a89996ac890258f182af270d81a2d6eb1f277e0986f720189bc463ab88b5b869`, CharacteristicTwoHochschildOrbit `c601e15b0dda6886bef1a3f5128686c0442bd7a45de114e3d700659d63669cf8`, BinaryLengthTwoHochschild `0f38baf2ec14f0e4cf24728e8baf760ff9e84bffdc052add1cd7f852009e9cfd`, TensorAlgebraHochschildOne `4e378f6e7c521cec19e149b91f84055f80e4a33b8f84d91b05e633c9c4862b66`, TensorAlgebraHochschildZero `1abce32a6be89b5bacbdc4e706c4f59555639bf3b1163b75895d01339a07595c`, FreeAlgebraWordCutResolution `d6d51f005c124be2cd456c294985a2580df925f0cfe349e905cafd7703cd727b`.

## Mathematical scope

原题58–62、配对解答946–950及小混合复形、旋转范数和周期同调语境5–32、34–48在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。字母为 ULift Bool，在任意域的所在宇宙上取真实词 w=[x,y]。least_period_two 根据真最小正旋转周期的界并排除一次旋转确为两，word_index_one、repetitions_one 核验轨道长度2、整数重复次数1。wordIndex 由已证真实 List.rotate 轨道枚举重编号成 Fin 2，wordIndex_value、word_order 核实真实顺序 xy,yx；wordCoord 构造原词轨道函数的真实线性同构至双坐标空间。rotation_actual_coordinates 核实例化确证真实一次旋转化为交换坐标，actual_boundary_coordinates 由实际词差值得 b=1−rho，actual_norm_coordinates_binary 遍历真实词长两个位置，得到 B′=1+rho。small_boundary_eq、small_norm_eq 严格把这两个真实坐标算子和已证的 CyclicOrbitHomology 小混合复形算子识别，small_boundary_matrix、small_norm_matrix 以真实线性映射矩阵给 [[1,−1],[−1,1]] 和 [[1,1],[1,1]]，both_matrices 在真正 CharP k 2 下变成两张全1矩阵。small_operators_equal、both_kernels_images 证两真实映射的核和像均恰是轨道和的实际一维子模；length_zero_repetitions_nonzero 证轨道长度在域中为零而整数重复数标量非零。small_periodic_vanishing 使用已证明的实际两项小混合复形周期链复形的 ModuleCat 同调定理，给该真实有穷小模型任意整数次同调 IsZero，未将结论当假设。题目解答在小模型内的所有明确计算、矩阵、核像及实际周期模型同调消失已完整核证；但一般从自由代数的正规化 Hochschild 混合 bar 复形到小模型的比较及其无限周期总化的拟同构仍未核证，故对完整原代数 HP 的解释保守登记 partial，不将小模型结果冒称绝对 HP。

## Verification

24 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
