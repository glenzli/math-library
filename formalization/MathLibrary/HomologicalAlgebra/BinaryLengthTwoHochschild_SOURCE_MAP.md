# Actual two-letter length-two Hochschild bases

- Exact source: [books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md:75–79](../../../books/homological-algebra/26_tensor_algebra_hochschild_and_cyclic_words.md#L75-L79), SHA256 `ebefc6803eb2d35b8bf9ad6880f8850cff3d236809492146bd202114ed108561`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:912–916](../../../books/homological-algebra/SOLUTIONS.md#L912-L916), SHA256 `44c01618fa443a0ea611c6ecfc39438c7eb2f303216d2c37b31a7a5bf0c641b0`.
- Fixed Git revision: `b51c9778a84c1a4f5822a40f815f817315316274`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: 25–44: `a3e56c8999fe821fe8785e931eba3e0af891d4af97549cc0aaac1de30621a700`.
- Published direct/transitive dependencies exact SHA: TensorAlgebraHochschildOne `4e378f6e7c521cec19e149b91f84055f80e4a33b8f84d91b05e633c9c4862b66`, TensorAlgebraHochschildZero `1abce32a6be89b5bacbdc4e706c4f59555639bf3b1163b75895d01339a07595c`, FreeAlgebraWordCutResolution `d6d51f005c124be2cd456c294985a2580df925f0cfe349e905cafd7703cd727b`.

## Mathematical scope

原题75–79、配对解答912–916及长度齐次旋转复形及轨道基语境25–44在固定 Git base、独立数学审核 R02 树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前 Git 与工作树逐字一致。字母 x=false,y=true，C 是真正 Mathlib Cycle Bool 的长度二子类型。xx、xy、yy 是真实三个旋转类，xy_yx 通过 Cycle 真实等价判定证 xy∼yx，cycles_distinct 与 cycleEnum_injective 证不同轨道，cycleEnum_surjective 对任意长度二循环词穷尽两字母的四种情况，得到实际 Fin 3≃C，positiveEquiv 证正长度条件无损。V 是在两字母上的自由 k-模，A 是其实际张量代数，freeAlgebraEquiv 是至 FreeAlgebra k Bool 的真正 k-代数同构，freeAlgebraEquiv_word 将 A 的实际词基送至对应自由代数词基。H0 是此前已证实际正规化 bar 零次余核的长度二齐次部分；H1 是此前已证实际正规化 bar 一次同调 ker(b₁)/im(b₂) 的长度二齐次部分；两者不被替换为仅同维的空间。basis0、basis1 从已经严格构造的真实轨道基沿所证有限索引双射重编号，均为实际 Module.Basis 结构。basis0_class 逐一确定真实类 [xx],[xy],[yy]，yx_class_eq_xy 证明实际 [yx]=[xy]。markCoords 是此前已证的一次 bar 同调到实际标记链核的线性同构；basis1_marked 对任意标记链坐标逐点严格计算（所有非长度二坐标也为零），得 xx、xy+yx、yy 的确切 Finsupp 向量。后接最终字母即是教材所述整词，因此混合轨道是真正的两词之和，而非单一旋转代表。hh0_dim、hh1_dim 由真实基核得两者维数3，对任意域无字符限制。完整原题和答案；未重复一般轨道基比较，也未声称完成一般 Hochschild–Tor 比较、任意高次同调或一般自由双模分解。

## Verification

32 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
