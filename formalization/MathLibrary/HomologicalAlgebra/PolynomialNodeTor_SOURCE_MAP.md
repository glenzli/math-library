# Two polynomial coordinate axes: actual periodic derived Tor

- Exact source: [books/homological-algebra/18_hypersurface_matrix_factorizations_and_periodicity.md:51–55](../../../books/homological-algebra/18_hypersurface_matrix_factorizations_and_periodicity.md#L51-L55), SHA256 `13255fb0e82f29a7919241ea1f9bc09b4f73f34b86573424682055a491346099`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:573–577](../../../books/homological-algebra/SOLUTIONS.md#L573-L577), SHA256 `e46be2ebafc9736832e9ab19dfce78f82f96b5f2159c33e67feccb80ef9ba8ec`.
- Fixed Git revision: `d1e45e69f6cb741d3fef8738b2c638d38ab08f17`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- The paired source is self-contained; no held general theorem or changed example is used as a premise.
- No project dependencies; pinned Mathlib only.

## Mathematical scope

独立原题51–55与配对答案573–577在固定Git base、独审R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前Git及工作树逐字一致。原题及答案自足给出R、M、N及逐层微分；本证明直接计算此具体对象，不调用、复刻或修改一般18.1定理、例18.3或其来源差异。实际S=k[x][y]，twoVariableEquiv 用Mathlib标准两变量多项式等价识别 MvPolynomial(Fin2) k，twoVariable_x/y 明确变量对应、bivariateIdeal_map/nodeEquiv/nodeEquiv_x/y 运输实际理想商及坐标，R 是真正 k[x,y]/(xy)，M/N 是两个实际主理想商。XY_ne_zero/XY_regular 从多项式整环无零因子证原方程非零因子；xy_zero、ann_x、ann_y 直接从商代表的乘法、整环内消去证两个实际消去理想。step/differential 在次数i+1到i取 x（i偶）、y（i奇）；differential_comp/differential_exact、augmentation_exact/zero 证全部真实正合，resolution 构造真正的Mathlib ProjectiveResolution及向M的增广拟同构。evalR/evalN/backN/nEquiv 为真正N≃k[x]双逆，evalN_x 运输x到真多项式变量，y_nred_zero、nMul_y_zero、nMul_x_injective 分别证N上乘y为零、乘x单射。tensor_mul_comm 真实验证tensorRight N作用后的正则模微分沿张量单位同构变成乘x/乘y。nShortIso/positiveTorIso 调Mathlib实际左导出同构得到每个正次Tor到真实短复形同调；odd_short_exact/oddTor_isZero 在正奇数次证明真实导出对象为零。residueN 是真实评值x=0的R线性映射，residueN_ker和surj证其核恰为xN，axisCokernelEquiv 得实际 N/xN≃ₗ[R]k。evenTorEquiv 用实际偶数次零出边/乘x入边通过真cokernel及导出同构得到正偶数次Tor与共同剩余域的R线性同构，zeroTorEquiv 单独以第零次最右余核实现零次Tor≃ₗ[R]k。全部原题答已实现，未主张一般矩阵分解定理，也未复制Mathlib标准结论。

## Verification

80 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
