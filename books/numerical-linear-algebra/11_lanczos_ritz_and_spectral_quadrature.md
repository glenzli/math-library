# 第十一章　三项递推怎样给出可校验的近似特征值

一个很大的对称矩阵也许根本没有显式存储，手边只有「给一个向量，返回矩阵乘积」的过程。第七章的相似变换需要看到矩阵条目，第九章的 Arnoldi 可仅用乘积，但每次新增方向要对所有旧方向正交化。对称情形有一条更短的路：旧方向之间的信息集中到三对角矩阵里；这个小矩阵既能提出一组近似特征值，又能给出不必再乘大矩阵的残差，甚至可以估计某个初始向量所看到的谱矩。

## 11.1 对称性为什么使前面两项足够

设 $A\in\mathbb R^{n\times n}$ 实对称，不要求正定。取单位初始向量 $v_1$，置 $v_0=0,\beta_0=0$。在精确算术中，第 $j$ 步计算
$$
u_j=Av_j-\beta_{j-1}v_{j-1},\qquad
\alpha_j=v_j^\mathsf Tu_j,\qquad
w_j=u_j-\alpha_jv_j,\qquad \beta_j=\|w_j\|_2 .
$$
若 $\beta_j>0$，定义 $v_{j+1}=w_j/\beta_j$；否则停止。令 $V_k=[v_1,\ldots,v_k]$，$T_k$ 是对角为 $\alpha_1,\ldots,\alpha_k$、相邻副对角为 $\beta_1,\ldots,\beta_{k-1}$ 的对称三对角矩阵。这是对称 Lanczos 递推，其早期原始推导见 [Lanczos 1950 年论文](https://nvlpubs.nist.gov/nistpubs/jres/045/4/cnt045-4.htm)。

**定理 11.1（Lanczos 关系与不变子空间停止）。** 在没有提前停止时，$V_k$ 的列是 $\mathcal K_k(A,v_1)$ 的正交归一基，且
$$
AV_k=V_kT_k+\beta_k v_{k+1}e_k^\mathsf T,\qquad T_k=V_k^\mathsf TAV_k .
$$
若 $\beta_k=0$，上式最后一项视为零，$\operatorname{ran}V_k$ 已是 $A$ 的不变子空间；它未必是整个 $\mathbb R^n$。

**证明。** 假设前 $j$ 个向量正交归一且此前递推成立。对 $i\le j-2$，内积 $v_i^\mathsf TAv_j=(Av_i)^\mathsf Tv_j=0$，因为此前递推的 $Av_i$ 只含 $v_{i-1},v_i,v_{i+1}$。对 $i=j-1$ 的内积恰为 $\beta_{j-1}$，同样由对称性与上一次递推得到；对 $i=j$ 的是 $\alpha_j$。减去这两项后，$w_j$ 与所有已有方向正交。若不为零，归一化扩充一维。每个新向量是 $A v_j$ 与已有方向的线性组合，因此在下一阶 Krylov 空间中；反过来从 $v_1$ 开始，用逐列递推可见 $A^r v_1$ 落在前 $r+1$ 个方向内。由此得到空间等式。逐列排列递推即得三对角关系；左乘 $V_k^\mathsf T$ 得压缩矩阵公式。若余量恰为零，关系直接给出不变性。

这里短递推所依赖的是精确正交；有限精度下旧方向可能重新进入递推，导致重复的 Ritz 读数。下面的残差公式是精确算术恒等式，数值应用若没有控制正交化误差，应独立重算实际残差。

## 11.2 Ritz 值有区间，Ritz 向量有残差

**定理 11.2（Ritz 夹逼和残差证书）。** 写 $A$ 的特征值为 $\lambda_1\le\cdots\le\lambda_n$，$T_k$ 的特征值为 $\theta_1\le\cdots\le\theta_k$，均计重数。则
$$
\lambda_i\le\theta_i\le\lambda_{i+n-k}\qquad(1\le i\le k).
$$
若 $T_k y=\theta y,\|y\|_2=1$，则单位 Ritz 向量 $q=V_k y$ 满足
$$
\|Aq-\theta q\|_2=\beta_k|e_k^\mathsf T y|,\qquad
{\operatorname{dist}}(\theta,\operatorname{spec}A)\le\beta_k|e_k^\mathsf T y|.
$$

**证明。** Courant–Fischer 最小最大式在 $k$ 维子空间 $\operatorname{ran}V_k$ 中限制了比较空间，因此只能提高第 $i$ 个最小值。取全空间内前 $i+n-k$ 个特征方向张成的空间，其与 $\operatorname{ran}V_k$ 的交正好至少有 $i$ 维；在交中能量商不超过 $\lambda_{i+n-k}$，证明第二个不等式。Lanczos 关系乘 $y$ 后，$V_k T_k y$ 和 $\theta q$ 相消，只留 $v_{k+1}$ 项（停止时为零），给出残差范数。最后把单位向量 $q$ 在 $A$ 的正交特征基中展开，残差平方为各 $|\lambda_j-\theta|^2$ 按系数平方加权的和，至少等于到谱的距离平方。

**例 11.3（小残差不能自动定位序号）。** 取 $A=\operatorname{diag}(1,2,5)$ 以及 $v_1=(0,1,0)^\mathsf T$。一步得到 $T_1=[2]$、$\beta_1=0$，残差为零，确实认证了特征值 $2$。但初始向量不含另外两个方向，故无法把这个唯一的 Ritz 值叫作「全矩阵最小特征值」；端点特征向量是否被初值看见，还需单独的条件。若确知 $\theta$ 只靠近一个简单的 $\lambda_*$，且其他特征值距 $\theta$ 至少 $\gamma>0$，同一个加权平方和能给出 $\|q-\langle u_*,q\rangle u_*\|_2\le\|Aq-\theta q\|_2/\gamma$，其中 $u_*$ 是对应的单位特征向量。

## 11.3 小矩阵不仅近似谱点，也保存谱矩

**定理 11.4（低阶谱矩与求积）。** 若已得到 $k$ 个 Lanczos 方向，则每个次数不超过 $2k-1$ 的多项式 $p$ 都满足
$$
v_1^\mathsf T p(A)v_1=e_1^\mathsf T p(T_k)e_1.
$$
对任意在包含 $\operatorname{spec}A$ 的实闭区间 $[\ell,u]$ 上连续的 $f$，且任意这样的多项式 $p$，
$$
\left|v_1^\mathsf T f(A)v_1-e_1^\mathsf T f(T_k)e_1\right|
\le2\max_{t\in[\ell,u]}|f(t)-p(t)|.
$$
这里矩阵函数按对称谱分解定义；若 $y_i$ 是 $T_k$ 的一组正交归一本征向量，右侧近似 $e_1^\mathsf T f(T_k)e_1$ 等于 $\sum_i |e_1^\mathsf T y_i|^2 f(\theta_i)$，故是有非负权重且权重和为一的谱求积。

**证明。** 当 $0\le r\le k-1$，有 $A^r v_1=V_k T_k^r e_1$。归纳中每次用 Lanczos 关系时，额外项含 $e_k^\mathsf T T_k^r e_1$，而 $r<k-1$ 的三对角矩阵幂不会将第一个位置传播到第 $k$ 个，所以它为零。对次数 $j\le2k-2$，拆成 $j=r+s$（二者都不超过 $k-1$），利用 $A$ 对称，将标量矩写成 $(A^r v_1)^\mathsf T(A^s v_1)$，用 $V_k^\mathsf TV_k=I$ 即得 $e_1^\mathsf T T_k^j e_1$。最高次 $j=2k-1$ 写成 $(A^{k-1}v_1)^\mathsf T A(A^{k-1}v_1)$，然后用 $V_k^\mathsf TAV_k=T_k$。这给出所有幂，再由线性得到多项式。

对连续 $f$，先从两侧分别减去 $p$，多项式项刚好抵消。定理 11.2 确保 $T_k$ 的谱也在原区间内，于是两个剩余项都由对应单位向量的谱权重控制，绝对值各不超过区间上 $f-p$ 的最大值。展开 $e_1$ 在 $T_k$ 的正交基中，给出所列求积权重和归一性。

## 习题

<div data-mb-exercise="ch11-ex01">

**习题 11.1。** 取 $A=\operatorname{diag}(1,2,4)$，$v_1=(1,1,1)^\mathsf T/\sqrt3$。求 $\alpha_1,\beta_1$，并核对第一步 Ritz 值到最近特征值的距离不超过所认证的残差。

</div>

<div data-mb-exercise="ch11-ex02">

**习题 11.2。** 对 $A=\operatorname{diag}(1,2,3)$、$v_1=e_2$，求 Lanczos 停止时的子空间和全部可见的 Ritz 值。能否由其残差为零推出已经找到最大或最小特征值？

</div>

<div data-mb-exercise="ch11-ex03">

**习题 11.3。** 假设某个单位 Ritz 向量的实际残差范数为 $0.01$，且除一个简单特征值 $\lambda_*$ 外，其余特征值距 $\theta$ 都至少 $0.5$。求 $\theta$ 到 $\lambda_*$ 的距离上界和该向量正交于目标特征方向的分量上界。

</div>

<div data-mb-exercise="ch11-ex04">

**习题 11.4。** 只做一步 Lanczos（$k=1$），分别写出原矩阵对 $v_1$ 的二阶矩 $v_1^\mathsf T A^2v_1$、小矩阵的二阶矩和它们的差。解释为什么定理 11.4 不能把通用次数从 $2k-1$ 改成 $2k$。

</div>

<div data-mb-exercise="ch11-ex05">

**习题 11.5。** 若 $A$ 对称正定，已知谱在 $[\ell,u]$、$0<\ell<u$，用有限几何级数近似 $1/t$，为 $v_1^\mathsf T A^{-1}v_1-e_1^\mathsf T T_k^{-1}e_1$ 给出一个误差上界。再用子空间能量最优性证明此差非负。

</div>
