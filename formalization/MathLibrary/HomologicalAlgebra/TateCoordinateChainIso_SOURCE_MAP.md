# The node algebra: actual Tate chain coordinate isomorphism

- Exact source: [books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:80–84](../../../books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md#L80-L84), SHA256 `dcf8bad3743615f9035bce3656c52df2b87e7db6a57b487069adf3833371ae6d`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1479–1487](../../../books/homological-algebra/SOLUTIONS.md#L1479-L1487), SHA256 `c0621038adc65c54a873b65a269ddfa38a1096f39d7661f99ba3770fcabfd6d9`.
- Fixed Git revision: `22c71873143b05fc00bb0576b0493ed1cb09afda`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked source and answer plus relevant context byte-identical.
- Context hashes: books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:5–21: `4ddba7da74b84c1053b4fa906ae7670bd0268bafd1bde794e0fde8a366bc8aad`, books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:23–43: `1cf04bf2535349da1fcfd9e43ab7ab14f7e87cd61ee133c9f931582b6c34e97b`.
- No project dependencies; pinned Mathlib only.

## Mathematical scope

原题80–84、配对答案1479–1487、独立审核R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、固定Git base、当前Git及工作树中的相关定义和Tate微分上下文5–21、23–43逐字一致。不使用引言、历史引用的差异或一般Tate定理作公理。任意域k 的 R 是真实 MvPowerSeries (Fin 2) k 模 (XY) 的理想商，xy_zero 真证两坐标相乘为零。obj 第0次R、第n>0次R²，分别使用Koszul/除幂的原基：奇次 ξ_xγ^[r], ξ_yγ^[r]；正偶次 γ^[r], aγ^[r−1]。row、evenD、oddD 准确给出两种关系 z=yξ_x、z′=xξ_y 的全次数有符号微分。row_even_zero、even_odd_zero、odd_even_zero 由实际商关系证所有 D²=0；dhom/complex 构造真实 Mathlib ChainComplex。evenPhi 的真双逆分别是 (u,v)↦(u,v+u)、(u,v)↦(u,v−u)；phiComp/psiComp 在零次、正奇次为恒等，正偶次正是该更换，精确实现固定全部Koszul前缀并将γ′^[r]映为γ^[r]+aγ^[r−1]，而已有a因子的方向保持不变。even_phi_comm/odd_phi_comm 与 phiComm/psiComm 真验全部次数链条件包括r=1，coordinateIso 是实际链复形同构，fixes_zero、fixes_koszul_one、even_coordinate_formula、odd_coordinate_formula 明确原题全部分量。还从实际形式幂级数域无零因子和系数公式直接证明 ann_x/ann_y、X_dvd_of_X_dvd_Y_mul、row_kernel，再构造 row_even_exact、even_odd_exact、odd_even_exact、exact_dhom_false 真证正次数正合。residue 是真正商诱导常数项映射；constant_zero_split/residue_kernel 逐项系数分解证明增广核恰为x,y生成理想，residue_surj/augmentation_exact 给出真正满射与正合。obj_projective 直接利用两元素自由基的 Mathlib projective_of_free，resolutionFalse 真构造实际 ProjectiveResolution，包括增广拟同构；resolutionTrue 沿已经证明的链同构运输拟同构，resolution_augmentation_comm 真证两个增广相容。完整覆盖原题及题答，不声称一般完全交Tate构造或其乘法（这里只需链复形同构），没有额外假设。

## Verification

63 actual named Lean declarations compiled with pinned Lean 4.29.1 and Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, no shared edits, commit, or push.
