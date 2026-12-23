# 第十八章　平稳分布没改，为什么长时间平均反而变准了

两条游走可以在每个时刻都看到同一份平稳分布，却在一长串读数的平均上表现不同。连续几次的相关若同号，会让误差积起来；若沿一个有方向的循环走，前半圈的读数经过后半圈有机会抵消。下面固定产生耗散的对称生成元，只改不直接耗散平方能量的反对称部分，来量这笔长期方差账。

## 18.1　累积方差等于一个零均值 Poisson 解的读数

沿用[上一章](17_nonreversible_chains_and_singular_value_contraction.md)，设有限状态链从平稳分布 $\pi$ 启动，生成元 $L=S+A$，对称部分 $S$ 的支撑连通。对一个实的零均值读数 $f$，令
$$
 I_t=\int_0^t f(X_s)\,ds,\qquad
 C_f(s)=\langle f,T_s f\rangle_\pi.
$$

**命题 18.1（时间积分的渐近方差）。** 有
$$
 \sigma_L^2(f):=\lim_{t\to\infty}\frac{\operatorname{Var}_\pi(I_t)}{t}
 =2\int_0^\infty C_f(s)\,ds
 =2\langle f,(-L)^{-1}f\rangle_\pi ,
\tag{18.1}
$$
这里逆只取在 $H_0$ 上。

**证明。** 平稳性及 Markov 性给 $\mathbb E_\pi[f(X_u)f(X_v)]=C_f(v-u)$（$v\ge u$），均值项为零。因此积分平方并按前后次序分区，
$$
 \frac{\operatorname{Var}_\pi(I_t)}{t}
 =2\int_0^t (1-s/t)C_f(s)\,ds.
$$
由命题 17.3，$|C_f(s)|\le e^{-\lambda s}\|f\|_\pi^2$；支配收敛得到第一个等号。$-\int_0^\infty L T_s f\,ds=f$，因为 $d T_s f/ds=L T_s f$，且 $T_s f\to0$。在有限维 $H_0$ 上，$-L$ 因估计 $\langle u,-Lu\rangle_\pi\ge\lambda\|u\|_\pi^2$ 而无核，从而可逆。故积分给出其逆作用，完成证明。这是渐近二阶矩的结论，未用它替代中心极限定理。

## 18.2　固定对称部分时，反对称漂移只会减少这一方差

记 $H=-S|_{H_0}$，它是正定自伴算子；以下 $A$ 也限制在 $H_0$。把 $\sigma_S^2(f)$ 用 (18.1) 对相同平稳分布下的可逆链定义。

**定理 18.2（方差比较与等号条件）。** 若
$$
 K=H^{-1/2} A H^{-1/2},\qquad g=H^{-1/2}f ,
$$
则
$$
 \sigma_L^2(f)=2\langle g,(I+K^*K)^{-1}g\rangle_\pi,\qquad
 \frac{\sigma_S^2(f)}{1+\|K\|^2}\le \sigma_L^2(f)\le\sigma_S^2(f).
\tag{18.2}
$$
上界取等号当且仅当 $A H^{-1} f=0$。

**证明。** $-L=H-A=H^{1/2}(I-K)H^{1/2}$，$K^*=-K$。因此 (18.1) 的内积可化为 $\langle g,(I-K)^{-1}g\rangle_\pi$。对实 $g$，只留下该逆的自伴部分，而
$$
 \tfrac12[(I-K)^{-1}+(I+K)^{-1}]=(I-K^2)^{-1}=(I+K^*K)^{-1}.
$$
这里两个因子乘起来是 $I-K^2$，而 $I-K$ 与 $I+K$ 都可逆，因为各自的二次型对非零向量等于正的平方范数。$K^*K$ 半正定，谱落在 $[0,\|K\|^2]$，所以 (18.2) 夹住了 $2\|g\|_\pi^2=\sigma_S^2(f)$。等号只在 $g$ 落在 $\ker(K^*K)=\ker K$ 时出现；代回 $K,g$ 即 $A H^{-1} f=0$。命题比较的是已给定、确实合法的生成元：不能随意增大反对称矩阵而让某些真实跳转率变成负数。

## 18.3　环流会把相关曲线变成带振荡的衰减

**例 18.3（同一耗散、不同时间平均）。** 在 $n\ge3$ 点环上，用均匀分布，令沿正向与反向的跳转率分别为 $a,b$，$a,b\ge0,a+b>0$。取非恒定 Fourier 模态角 $\theta=2\pi j/n$，记
$$
 \alpha_\theta=(a+b)(1-\cos\theta)>0,\qquad
 \omega_\theta=(a-b)\sin\theta .
$$
生成元在复指数模态上的特征值是 $-\alpha_\theta+i\omega_\theta$。对该模态的实余弦（或非零实正弦）读数 $f$，相关函数为 $C_f(t)=\|f\|_\pi^2 e^{-\alpha_\theta t}\cos(\omega_\theta t)$，因为正弦和余弦相互正交且非退化的模态对有相同范数；若 $\theta=\pi$，只有实交替模态且 $\omega_\theta=0$，同样成立。将相关积分得到
$$
 \sigma_L^2(f)=2\|f\|_\pi^2\frac{\alpha_\theta}{\alpha_\theta^2+\omega_\theta^2}.
$$
与 $a,b$ 各取平均的可逆链相比，每个模态的指数范数衰减速度仍是 $\alpha_\theta$；但只要 $\omega_\theta\ne0$，时间平均的方差就严格变小。这给出不把混合、相关带符号面积和方差混为一谈的一个明确例子。

## 习题

<div data-mb-exercise="ch18-ex01">

**习题 18.1。** 令 $u=(-L)^{-1}f$。不用 $K$ 的显式逆，证明 $\sigma_L^2(f)=2\langle u,H u\rangle_\pi\le 2\langle f,H^{-1}f\rangle_\pi$。说明什么时候 Cauchy–Schwarz 取等。

</div>

<div data-mb-exercise="ch18-ex02">

**习题 18.2。** 在四点环上取 $a=2,b=0$，以 $f(j)=\cos(\pi j/2)$ 为读数。计算相关函数、非可逆链的渐近方差与对应可逆链的渐近方差。

</div>

<div data-mb-exercise="ch18-ex03">

**习题 18.3。** 若环长为偶数，取 $f(j)=(-1)^j$。直接核对 $AH^{-1}f=0$，说明为何即使环流很强，该读数的渐近方差也不因流向改变。

</div>

<div data-mb-exercise="ch18-ex04">

**习题 18.4。** 固定 $S,A$，令 $L_\eta=S+\eta A$，只考虑仍为生成元的 $\eta$。证明相应渐近方差不辨 $\eta$ 的正负，且随 $|\eta|$ 非增。说明这不同于声称任意 $\eta$ 都定义了链。

</div>

<div data-mb-exercise="ch18-ex05">

**习题 18.5。** 利用 $|C_f(s)|\le\|f\|_\pi^2e^{-\lambda s}$，证明有限时间的方差率偏差满足
$$
 \left|\frac{\operatorname{Var}_\pi(I_t)}t-\sigma_L^2(f)\right|
 \le \frac{2\|f\|_\pi^2(1-e^{-\lambda t})}{\lambda^2 t},\qquad t>0.
$$

</div>

[本章习题解答](SOLUTIONS.md#第十八章)
