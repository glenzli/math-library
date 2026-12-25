# 第一百一十五章 幂色散的 Strichartz 估计及锐导数损失

局部曲率控制了上一章的环带色散。现在将其转换为时间–空间混合范数，说明在同一组二次型容许指数下，次二次幂色散为什么需要空间导数，高于二次则能获得高频平滑。另给出全频容许指数与该局部容许关系的区别。时间积分的可容许指数由核衰减决定，而频率尺度的前因子最终反映为导数阶数，因此两种指数约束应分别追踪。

## 115.1 环带混合范数

沿用上一章传播 $U(t)$、相位幂 $\beta>1$、环带乘子 $P_N$。设 $2<r<\infty$，选择有限 $q$ 满足

$$
\frac2q+\frac1r=\frac12.
$$

因此 $q>4$，并记 $s_\beta=(2-\beta)/q$。我们证明

$$
\|U(t)P_N f\|_{L_t^q(\mathbb R;L_x^r(\mathbb R))}
\le C N^{s_\beta}\|f\|_2.
$$

**证明（TT*）。** 先在紧支撑时间及 Schwartz 空间测试函数上定义 $T_N f=U(t)P_N f$，则形式伴随

$$
T_N^*F=\int_\mathbb R P_N^* U(-s)F(s)\,ds.
$$

乘积 $P_NP_N^*$ 的乘子是 $|\chi(\xi/N)|^2$，满足上一章相同的核估计。与 $L^2\to L^2$ 的一致算子范数插值，对 $t\ne s$ 有

$$
\|U(t-s)P_NP_N^*h\|_r
\le C |t-s|^{-\gamma}N^{(2-\beta)\gamma}\|h\|_{r'},
\qquad \gamma=\frac12(1-2/r)=2/q .
$$

由一维 Hardy–Littlewood–Sobolev 分数积分（第10、97章中的结果），$0<\gamma<1$ 时，核 $|t|^{-\gamma}$ 从 $L^{q'}$ 有界映至 $L^q$，因为 $1/q=1/q'-(1-\gamma)$、$1<q'<1/(1-\gamma)$。Minkowski 积分不等式给

$$
\|T_NT_N^*F\|_{L^q_tL^r_x}\le C N^{2s_\beta}\|F\|_{L^{q'}_tL^{r'}_x}.
$$

随后

$$
\|T_N^*F\|_2^2=\langle T_NT_N^*F,F\rangle
\le C N^{2s_\beta}\|F\|_{L^{q'}_tL^{r'}_x}^2.
$$

由有限指数混合范数的对偶和稠密性得到 $T_N$ 所需界。所有积分可先在紧支撑时间测试上进行，再由上述有界估计延拓。对于 $r=2,q=\infty$，相同结论直接由 $L^2$ 酉性给出，此时 $s_\beta=0$。本章全频平方函数论证不包含 $r=\infty$。

上述 $TT^*$ 还给出迟后环带界：

$$
\left\|\int_{s<t}U(t-s)P_NP_N^*F(s)\,ds\right\|_{L^q_tL^r_x}
\le C N^{2s_\beta}\|F\|_{L^{q'}_tL^{r'}_x}.
$$

原因在于使用绝对值的时间核，限制 $s<t$ 后仍受同一正核控制。这不需要通过从全时间有符号算子到迟后算子的通用定理来推导。

## 115.2 频带求和与齐次 Sobolev 指数

沿用上一章的光滑环带记号。为分解全部非零频率，这里另取非负 $\chi\in C_c^\infty(\{1/2<|\xi|<2\})$，使 $\sum_{N\in2^{\mathbb Z}}\chi(\xi/N)=1$ 对每个 $\xi\ne0$ 成立。先取同一环带内的非负光滑截片 $\rho$，在 $3/4\le|\xi|\le3/2$ 上严格为正。对 $\xi\ne0$，令 $s(\xi)=\sum_{N\in2^{\mathbb Z}}\rho(\xi/N)$。每个非零频率都能缩放到这个正值环带内，因此 $s(\xi)>0$。这个和局部有限，且对 $N\in2^{\mathbb Z}$ 有 $s(\xi/N)=s(\xi)$，故取 $\chi=\rho/s$ 并在零处置零就得到所需分割。

令 $P_N$ 为符号 $\chi(\xi/N)$ 的算子。选择固定光滑扩大环带 $\widetilde\chi$，在 $\chi$ 的支撑上等于 $1$，并仍紧支撑在 $1/2<|\xi|<2$ 内。它的缩放乘子记为 $\widetilde P_N$。有限个 $v_N\in L^2\cap L^r$ 的频谱若分别落在 $\chi(\xi/N)$ 的支撑内，则 $\widetilde P_Nv_N=v_N$。[第三十一章定理 31.4](31_marcinkiewicz_multipliers_and_interval_projections.md) 的环带合成界因此给出
$$
\left\|\sum_N v_N\right\|_{L^r}
\le C_r\left\|\left(\sum_N|v_N|^2\right)^{1/2}\right\|_{L^r},\qquad 1<r<\infty .
$$

现在先设 $\widehat f$ 光滑紧支撑且远离零，只有有限个 $P_N f$ 非零。对每个固定 $t$，$U(t)P_N f$ 仍是 Schwartz 函数，频带不变，所以可以逐个时刻应用合成界。再用 $\widetilde P_NP_N=P_N$，将第1节的环带估计应用到 $U(t)\widetilde P_N(P_N f)$，得

$$
\begin{aligned}
\|U(t)f\|_{L^q_tL^r_x}
&\le C\left\|\left(\sum_N|U(t)P_Nf|^2\right)^{1/2}\right\|_{L^q_tL^r_x}\\
&\le C\left(\sum_N\|U(t)P_N f\|_{L^q_tL^r_x}^2\right)^{1/2}\\
&\le C\left(\sum_N N^{2s_\beta}\|P_N f\|_2^2\right)^{1/2}
\le C'\||D|^{s_\beta}f\|_2.
\end{aligned}
$$

第二步是对 $q/2,r/2\ge1$ 的混合范数三角不等式；最后一步来自 Plancherel、有限重叠和每个环带内 $N\asymp|\xi|$。因此全时间齐次 Strichartz 界在该稠密测试类上成立，并延拓到以 $\||D|^{s_\beta}f\|_2$ 完备化的齐次空间。这里用完备化作为齐次空间定义，避免未加条件地把低频奇异的分布都视为普通 $L^2$ 函数。

当 $\beta<2$，$s_\beta>0$ 表示导数损失；$\beta>2$，$s_\beta<0$ 表示高频平滑，但低频也要求相应的负阶齐次控制。不能将后者整体替换为非齐次负阶空间而无需处理低频。

## 115.3 导数指数与波包障碍

**定理（定量必要性）。** 对任意有限 $q,r\ge2$，若在全部远离零的光滑紧频支撑函数上有齐次全时估计

$$
\|U(t)f\|_{L^q_tL^r_x}\le C\||D|^s f\|_2,
$$

则必须

$$
s=\frac12-\frac1r-\frac{\beta}{q},\qquad
s\ge\frac{2-\beta}{q}.
$$

**证明。** 对 $f_\lambda(x)=\lambda^{1/2}f(\lambda x)$，左侧变为 $\lambda^{1/2-1/r-\beta/q}\|U(t)f\|_{L^q_tL^r_x}$，右侧为 $\lambda^s\||D|^sf\|_2$。固定非零测试函数，左侧范数在假定估计下有限且正。令 $\lambda\to0$ 与 $\lambda\to\infty$，得到指数等号。

再取固定非负非零 $\psi\in C_c^\infty(-1,1)$，$\widehat f_N(\xi)=\psi(\xi-N)$，输入的齐次范数与 $N^s$ 同阶。若 $|t|\le b N^{2-\beta}$、$|x+t\phi'(N)|\le b$，则令 $\eta=\xi-N$，减去常数和线性相位中对应于中心的部分，剩余

$$
(x+t\phi'(N))\eta+t(\phi(N+\eta)-\phi(N)-\phi'(N)\eta)
$$

绝对值至多 $b+C_\beta b$，取小固定 $b$ 则不超过 $\pi/3$。所以在该时空区域有 $|U(t)f_N(x)|\ge c>0$。每个时刻的空间截面长度为 $2b$，而时间长度为 $2bN^{2-\beta}$，因此混合范数不小于 $c' N^{(2-\beta)/q}$。比较 $N\to\infty$ 得必要不等式。

两式组合推出 $2/q+1/r\le1/2$。第2节选择的等号指数正是这个局部曲率约束的边界，$s=s_\beta$ 同时满足缩放和波包必要条件。

## 115.4 全频无导数估计的分岔

当 $\beta\ge2$，上一章已有全频传播估计 $|t|^{-1/\beta}$。对 $2<r<\infty$，选择 $q$ 满足

$$
\frac\beta q+\frac1r=\frac12.
$$

用 $L^2$ 酉性和全频色散插值，得到 $L^{r'}\to L^r$ 时间幂 $\gamma=(1-2/r)/\beta=2/q$。沿第1节 TT* 及 HLS 证明，只需把 $N$ 相关因子删除，便得

$$
\|U(t)f\|_{L^q_tL^r_x}\le C_{\beta,q,r}\|f\|_2.
$$

同理可直接得到向过去迟后积分的 $L_t^{q'}L_x^{r'}\to L_t^qL_x^r$ 界。这个结论的指数与第2节不同，除 $\beta=2$ 或能量端点外不重合。对于 $1<\beta<2$，即使同样的关系满足齐次缩放，$s=0$ 仍与第3节的严格正数 $(2-\beta)/q$ 矛盾。所以无导数全频 Strichartz 在该非平凡有限时间指数下不成立，不能只凭尺度齐次性猜测容许指数。

## 习题

<div data-mb-exercise="ch115-ex01">

完整核对二次型容许关系下 HLS 指数，且证明 TT* 算子范数的二进幂为 $N^{2(2-\beta)/q}$，而不是原传播估计的幂。

</div>

<div data-mb-exercise="ch115-ex02">

令 $\beta=3/2$、$r=6$。求二次型容许 $q$ 与导数损失 $s_\beta$；证明全频无导数齐次尺度的 $q$ 值不能成立。

</div>

<div data-mb-exercise="ch115-ex03">

令 $\beta=4$、$r=6$。比较二次型边界估计的导数指数与全频无导数估计的时间指数，并解释为什么不能直接把高频平滑结论看作全频负阶非齐次结论。

</div>

<div data-mb-exercise="ch115-ex04">

对第3节的固定宽度波包，严格计算时空移动条带的混合范数下界。若误把该条带视作固定中心的空间区间，会在哪一步失效？

</div>

<div data-mb-exercise="ch115-ex05">

在 $\beta\ge2$ 时，对有限容许 $q,r$ 的迟后 Duhamel 算子建立无导数混合界；说明为什么此证明不依赖一般迟后截断定理。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
