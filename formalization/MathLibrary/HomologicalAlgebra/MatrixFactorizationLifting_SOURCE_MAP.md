# 矩阵分解的余核模映射提升（命题19.1）

来源：《同调代数》第19章 [命题19.1](../../../books/homological-algebra/19_factorization_homotopy_and_stable_module_maps.md)，固定修订 `bda8991d8c2259f6c57c27e07300d730ae1b01b6`，7–20行，定义、完整命题及证明区间 SHA256 `31772f17521e64b18a3ca4fa590e38913346ca61fac765cb7697d0aa8cfc71d0`，固定修订整章 SHA256 `8cd85b494489d344828f75e26c4bcfdf130e23a2e1544daf67314dc2812dc746`。上章 [矩阵分解定义](../../../books/homological-algebra/18_hypersurface_matrix_factorizations_and_periodicity.md) 6–15行 SHA256 `efd1277e738a0e5c6f368522403e5a7f05b126f262be7257ec84f831a8f6163e`。上述两精确区间与严格独立数学审校冻结树 `a8eb2c963e9919fe82d1f8d7f753b37198a88932` 及当前逐字一致。审校后第19章及当前整章 SHA256 `32b0686910609b5d6994b807f6c7f0d40f61b99905c5e3f88ff41b38aa5d72ad`，与 HEAD 的差异只在19.3及19.4题，不涉及此命题。

[Lean 源码](MatrixFactorizationLifting.lean) · [局部来源索引](MatrixFactorizationLifting_SOURCE_INDEX.jsonl)

- `Coker,cokerKilled,cokerModule` 是真实 S-模余核、由 AB=fI 推出的 f-扭结性及真实商环 S/(f) 的模块结构。 `coker_mk_scalar` 明确真实商环标量作用；`factorization_injective` 由自由模对正则元的标量单射性和第二关系得到因子单射。
- `maps_range,inducedS,inducedCoker` 从第一相容关系构造实际商模映射；使用商环满射把它核证为真正 R-线性的映射，且逐点正确。
- `lifted_first_surjectivity` 复用自由模块投射性，真正构造 u₀；`firstLift_in_range` 验证像落在 C(Q₁)，复用 `codRestrictOfInjective` 得 u₁。 `second_compatibility` 用 AB=CD=fI、C 单射核证 u₁B=Du₀；`secondLift_unique` 给固定 u₀ 后的唯一性。
- `every_coker_morphism_induced` 在实际商环线性 Hom 中证明任意 φ 由两张相容的实际 S-线性提升诱导且等于原 φ。完整命题 19.1；不冒认 19.2 一般稳定 Hom 分类或 18.1 周期分解。18 个实际核验证声明，公理均标准。仅独立本地冻结，无提交推送。
