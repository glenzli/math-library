# Rectangular power-series quotient: degree-three Tate basis and genuine Betti numbers

- Exact source: [books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:68–72](../../../books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md#L68-L72), SHA256 `07984401d496079552eb82febfadb3c9f9fb1aaa0c33ea785f8ae9b0fee116ff`.
- Exact answer: [books/homological-algebra/SOLUTIONS.md:1462–1471](../../../books/homological-algebra/SOLUTIONS.md#L1462-L1471), SHA256 `fa160767e7a191f0b518b720b44f5b0e875052952a112427400a523e671e314c`.
- Fixed Git revision: `edd2a3f106ca87463bbfa730263d661441184c3f`; independently audited source tree `a8eb2c963e9919fe82d1f8d7f753b37198a88932`; exact marked stem/answer and relevant context byte-identical.
- Definition-context hashes: books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:7–43: `f034ff876a8c78fbb28663346e0e090865c2bf35a8505ff5dd715a9dc5c7c657`, books/homological-algebra/41_complete_intersection_tate_resolution_and_betti_series.md:47–58: `4feda1228cbe023436b9e70028c885368b62fc1c9394b51c3a38b25e1ec66065`.
- Dependencies: pinned Mathlib only, no prior project dependency or held theorem used.

## Mathematical scope

原题68–72、配对题解1462–1471及相关正则列/除幂微分定义与本章具体例7–43、47–58在固定Git base、独审R02树 a8eb2c963e9919fe82d1f8d7f753b37198a88932、当前Git与工作树逐字一致。R 是真正 MvPowerSeries (Fin 2) k 模 (X²,Y³) 的商。mem_ideal_iff 利用 Mathlib X_pow_dvd_iff 与真实幂级数按x坐标高低切分证明该理想恰为六个低系数的共同零点，coeffs/ofCoeffs 构造真实商与这六系数的双射，coeffs_x_pow/coeffs_y_pow 逐项证真实坐标乘法的移位公式；x_sq、y_cube 证实际环关系。hx/px 由真实六系数给出水平x链收缩与投影，hx_x_contract、x_hx_proj、px_x 与 hx_comm/px_comm 证明实际收缩等式、投影杀x与y移位交换。vertical_exact 以两种奇偶竖直微分 y/y² 逐个低系数构造任意竖直闭元的实际原像。基在次数n由 Fin(n+1) 双分次数 i,n−i 表示：每个双分次数的奇性决定其 ξ 的存在，整数部分除以2决定该因子的除幂指数，故每次数共有n+1个真正基符号。D 按水平乘x、带水平奇偶符号的竖直乘y或y²定义，正是本题 (41.1) 在此张量顺序的坐标形式。D_sq 证明全部次数平方为零；D_exact 先逐列用hx收缩所有非零水平列，唯一首列剩余为px，再用竖直闭元原像填回，得到对任意正次实际闭链真原像，不依赖假设一般Tate正合定理。res 为实际商环原点剩余映射，origin_ker/primality（originIdeal_span, originIdeal_maximal, originIdeal_unique）证明真实剩余域核为(x,y)且是唯一极大理想；augmentation_exact 证明次数零精确增广。complex/resolution 给实际 rank-(n+1) 自由投射增广复形及拟同构。D_res_zero、tensor_diff_zero 与 linearYoneda_d_zero 证明每次数微分条目在真极大理想中，以及实际剩余域张量和Hom微分全为零。torEquiv、extEquiv 通过真正 Mathlib ProjectiveResolution 的常见左导出与Ext比较、实际同调及有限自由基张量/Hom同构，分别给真实 Tor^R_n(k,k) 和 Ext^n_R(k,k) 的域维数 n+1；actual_tor_degree_three/degree3_betti 得真实 β₃=4。basis 是真 Pi.basisFun，次数三 i=3,2,1,0 分别为 ξₓγₓ, ξᵧγₓ, ξₓγᵧ, ξᵧγᵧ，次数二的坐标顺序 i=0,1,2 为 γᵧ, ξₓξᵧ, γₓ；D3 四个独立等式逐列精确给出原题 (xγₓ, yγₓ+xξₓξᵧ, xγᵧ−y²ξₓξᵧ, yγᵧ)。D2_formula 与 D2 四个等式直接按原题各列乘积与真实 x²,y³=0 复算，不只引用抽象 D_sq。完整原题配对答案，任意特征（含2、3）；未冒认一般正则列的Tate正合定理或一般Betti级数已形式化。

## Verification

125 named Lean declarations compiled with actual Lean 4.29.1 and pinned Mathlib 5e932f97dd25535344f80f9dd8da3aab83df0fe6. Actual axiom reports contain only allowed propext, Classical.choice, Quot.sound. No placeholders, shared edits, commit, or push.
