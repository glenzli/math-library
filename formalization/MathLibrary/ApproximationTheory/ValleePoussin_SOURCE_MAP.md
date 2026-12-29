# Approximation theory — Ch.17 exact source map

Fixed revision `37c3c1b29ead8fc126872ee508b73188422f7a03`. Pinned Lean 4.29.1, Mathlib 5e932f97. Ten source objects, five paired exercise answers; exact spans and declarations in JSONL.

- 7–11 definition h-0e35db3ddf471cbf: 实际 C[-1,1] 经余弦变换为实偶周期函数并保一致范数，实际 Chebyshev 对应与归一 Fourier 系数及卷积。 实际余弦满射、Chebyshev T 与多项式空间张成；AddCircle(2π) 的实际连续复提升，Mathlib 归一 Haar 系数和区间 Bochner 积分相等，实偶性消掉虚部；实际有限余弦核卷积与多项式输出完全相等。
- 13–21 proposition h-e3c653586c424935: 真实 Fejér 核 F_m=|Σ exp(iju)|²/m 非负、归一积分为1、一致算子范数≤1、全部整数频率的三角乘数及有界次数 m−1，非零频率严格衰减。 复用固定 Jackson 的实际平方和展开；真实余弦正交区间积分，归一卷积与 Chebyshev 输出实际相等；系数乘数对所有整数 k，包括带外及零频不遗漏。
- 25–47 theorem h-8f1ddcb207cfb349: 实际 de la Vallée Poussin 滤波器的加权 Fejér 组合、平坦通带乘数、输出次数≤m−1、再现全部次数≤n、算子范数≤(m+n)/(m−n)、近最佳误差≤2m/(m−n)E_n；m=2n 时3及4。 实际线性连续算子、全部 Chebyshev 低频、完整实际多项式空间；最优误差为真实 infDist 且最佳多项式存在；卷积核有限，未假设 Fourier 级数绝对收敛。
- 49–49 remark h-eac6f1027520cccc: n=3,m=6 通带0至3完整再现、4和5分别2/3、1/3，更高频完全丢弃；实际一致范数不超过3。 精确频谱乘数、算子范数及真正 E_n 衡量的上一条定理，未将其替换成 E_(m−1)。
- 53–68 theorem h-3c3824043114bc9c: 真实偶 Fourier 尖截断是有限 Chebyshev 算子，其精确一致范数为归一 Dirichlet 核绝对积分且为 Θ(log(n+1))，含精确调和和下界。 真实正负整数指数求和与实核相等，真卷积，连续测试函数 D/(|D|+ε) 直接误差≤ε 达到下确界；实际 sin 等比和恒等式、近零界与 π/u 界、每个完整半波绝对积分2/A及真实调和和的上下比较。
- 74–78 exercise h-c72ef50e392b0edb: 真实 V_(3,6) 作用于 1+2T₃+3T₄−6T₅+8T₆ 精确输出1+2T₃+2T₄−2T₅。 全部真实有限 Chebyshev 模式在实际连续函数算子下的精确等式，逐项线性乘数，不是数值模拟。
- 80–84 exercise h-1e5456995724bfae: T_n 的实际最佳误差 E_n=0、Fejér 滤波后真实一致误差恰 n/m>0，因此任何有限常数无法给所述近最佳界。 实际多项式子空间含 T_n，真实 norm T_n=1 及乘数，完整量词对每个实常数。
- 86–90 exercise h-caa5443b7dde4f76: m−1≤23 且近最佳常数≤4 时 n 的最大值12，m=24,n=12 实际达到。 真实整数约束与分母正的实数不等式直接化简；证明具体实际滤波器的次数上界和近最佳误差，不仅算术。
- 92–96 exercise h-cb47e5851a6b60d5: 任意实际 Fourier 系数指数衰减 Cρ^−|k| 的连续实偶提升，V_(n,2n) 的实际一致误差≤2C/(ρ−1)ρ^−n。 使用 Mathlib 对绝对可求和 Fourier 系数的真实点态求和定理；误差充足带内为0、带外乘数≤1，全部整数经对称和正整数尾部、真实等比求和精确常数。
- 98–102 exercise h-5fa5ee662f1f4ba0: V_(1,2) 实际核 1+2cos u，u=π 为−1，实际偶函数一致算子精确范数1/3+2√3/π，严格介于1与3。 实际连续符号近似给精确核绝对积分，余弦在[0,π]反单调、换号点2π/3、正负两区真实积分，严格数值不等式。

Independent project-local module importing frozen Jackson, Alternation and BestPolynomial dependencies; no shared entry mutation.
